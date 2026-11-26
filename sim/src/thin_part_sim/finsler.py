"""Teichmuller (Finsler) norm on the Teichmuller space of a punctured projective plane.

N_{1,p} is RP^2 minus p points.  Its orientation double cover is the Riemann sphere minus
the 2p points z_i and sigma(z_i), sigma(z) = -1/conj(z).  A tangent vector is a set of
velocities of the z_i.  The Teichmuller norm is

    F(v) = sup_q  pi * Re sum_j Res_{w_j}(q) * wdot_j  /  int |q| ,

over quadratic differentials q = P(z) dz^2 / prod_j (z - w_j), deg P <= m - 4, with simple
poles at the m = 2p punctures w_j.  (For a sigma-symmetric velocity the supremum over all
q equals the supremum over symmetric q, so we do not impose the symmetry.)

The L^1 norm is computed on the sphere with a quadrature that is exact-order near every
pole: geodesic polar coordinates centred at each pole, restricted to its Voronoi cell,
with panels graded geometrically towards the pole.
"""
import numpy as np
from scipy.optimize import minimize

GL_T = np.polynomial.legendre.leggauss(12)
GL_R = np.polynomial.legendre.leggauss(10)


def antipode(z):
    return -1.0 / np.conj(z)


def to_sphere(z):
    z = np.asarray(z, dtype=complex)
    d = 1.0 + np.abs(z) ** 2
    return np.stack([2 * z.real / d, 2 * z.imag / d, (np.abs(z) ** 2 - 1) / d], axis=-1)


def _cell_nodes(j, n, refine=1):
    """Quadrature nodes (points on S^2), weights and distance-to-own-pole for cell j."""
    nj = n[j]
    others = np.delete(n, j, axis=0)
    delta = others - nj  # differences, to avoid cancellation when two poles are very close
    one_minus_c = 0.5 * np.sum(delta**2, axis=1)
    a = np.eye(3)[np.argmin(np.abs(nj))]
    e1 = np.cross(nj, a)
    e1 /= np.linalg.norm(e1)
    e2 = np.cross(nj, e1)

    def rho_all(theta):
        t = np.outer(np.cos(theta), e1) + np.outer(np.sin(theta), e2)
        return np.arctan2(one_minus_c[None, :], t @ delta.T), t  # t is orthogonal to nj

    grid = np.linspace(0, 2 * np.pi, 1441)
    active = np.argmin(rho_all(grid)[0], axis=1)
    breaks = [0.0]
    for i in np.nonzero(active[1:] != active[:-1])[0]:
        lo, hi, klo = grid[i], grid[i + 1], active[i]
        for _ in range(40):
            mid = 0.5 * (lo + hi)
            if np.argmin(rho_all(np.array([mid]))[0][0]) == klo:
                lo = mid
            else:
                hi = mid
        breaks.append(0.5 * (lo + hi))
    breaks.append(2 * np.pi)
    edges = []
    for lo, hi in zip(breaks[:-1], breaks[1:]):
        k = max(1, int(np.ceil((hi - lo) / (np.pi / (6 * refine)))))
        edges += list(np.linspace(lo, hi, k + 1)[:-1])
    edges.append(2 * np.pi)
    edges = np.array(edges)
    xt, wt = GL_T
    theta = (0.5 * (edges[1:] + edges[:-1])[:, None] + 0.5 * (edges[1:] - edges[:-1])[:, None] * xt).ravel()
    wtheta = (0.5 * (edges[1:] - edges[:-1])[:, None] * wt).ravel()
    rho, t = rho_all(theta)
    rmax = rho.min(axis=1)

    dnn = 2 * np.arcsin(np.sqrt(one_minus_c.min() / 2))
    levels = int(np.ceil(np.log2(max(rmax.max() / (dnn / 4), 2.0)))) + 1
    fr = np.concatenate([[0.0], 2.0 ** -np.arange(levels, -1, -1.0)])  # 0, 2^-L, ..., 1
    if refine > 1:
        fr = np.unique(np.concatenate([fr, 0.5 * (fr[1:] + fr[:-1])]))
    xr, wr = GL_R
    frac = (0.5 * (fr[1:] + fr[:-1])[:, None] + 0.5 * (fr[1:] - fr[:-1])[:, None] * xr).ravel()
    wfrac = (0.5 * (fr[1:] - fr[:-1])[:, None] * wr).ravel()

    r = rmax[:, None] * frac[None, :]
    w = wtheta[:, None] * rmax[:, None] * wfrac[None, :] * np.sin(r)
    x = np.cos(r)[..., None] * nj + np.sin(r)[..., None] * t[:, None, :]
    return x.reshape(-1, 3), w.ravel(), r.ravel()


class Config:
    """A configuration of m poles on the sphere, with its quadrature."""

    def __init__(self, w, refine=1):
        self.w = np.asarray(w, dtype=complex)
        m = len(self.w)
        self.D = m - 4
        n = to_sphere(self.w)
        xs, ws, dens = [], [], []
        for j in range(m):
            x, wq, r = _cell_nodes(j, n, refine)
            chord = np.linalg.norm(x[:, None, :] - n[None, :, :], axis=2)
            chord[:, j] = 2 * np.sin(r / 2)
            xs.append(x)
            ws.append(wq)
            dens.append(1.0 / np.prod(chord, axis=1))
        x = np.concatenate(xs)
        const = 2.0 ** (m - 2) / np.prod(np.sqrt(1 + np.abs(self.w) ** 2))
        self.omega = np.concatenate(ws) * np.concatenate(dens) * const
        # homogeneous coordinates: z = z1 / z2 with |z1|^2 + |z2|^2 = 1, z2 >= 0
        h = np.hypot(x[:, 0], x[:, 1])
        phase = np.where(h > 0, (x[:, 0] + 1j * x[:, 1]) / np.where(h > 0, h, 1), 1.0)
        z1 = phase * np.sqrt((1 + x[:, 2]) / 2)
        z2 = np.sqrt((1 - x[:, 2]) / 2)
        # basis b_k = z^k (1 + |z|^2)^(-D/2) = z1^k z2^(D-k)
        self.B = np.stack([z1**k * z2 ** (self.D - k) for k in range(self.D + 1)], axis=1)

    def l1(self, c):
        return float(self.omega @ np.abs(self.B @ c))

    def pairing_vector(self, wdot):
        """A with  pi * Re sum_j Res_j(q) wdot_j = Re sum_k c_k A_k.

        With this constant F is the Teichmuller norm (distance = (1/2) log K), which on the
        four-punctured sphere is half the curvature -1 hyperbolic metric; see finsler_check.py."""
        w = self.w
        diff = w[:, None] - w[None, :]
        np.fill_diagonal(diff, 1.0)
        res_scale = np.asarray(wdot, dtype=complex) / np.prod(diff, axis=1)
        return np.pi * np.array([np.sum(w**k * res_scale) for k in range(self.D + 1)])

    def norm(self, wdot, extra_constraints=(), starts=3):
        """Teichmuller norm of the tangent vector wdot.  `extra_constraints` are tangent
        vectors that q must annihilate (this computes the quotient norm modulo them)."""
        K = self.D + 1
        to_real = lambda A: np.concatenate([A.real, -A.imag])  # Re sum c_k A_k = to_real(A) . [Re c, Im c]
        a = to_real(self.pairing_vector(wdot))
        if K == 1 and not extra_constraints:
            c = np.array([1.0 + 0j])
            return abs(a[0] + 1j * a[1]) / self.l1(c)
        rows = [a] + [to_real(self.pairing_vector(e)) for e in extra_constraints]
        M = np.array(rows)
        rhs = np.zeros(len(rows))
        rhs[0] = 1.0
        y0 = np.linalg.lstsq(M, rhs, rcond=None)[0]
        _, s, vt = np.linalg.svd(M)
        null = vt[np.sum(s > 1e-12 * s[0]):].T
        Br, Bi = self.B.real, self.B.imag

        def fg(t):
            y = y0 + null @ t
            c = y[:K] + 1j * y[K:]
            p = self.B @ c
            ap = np.abs(p)
            u = np.where(ap > 0, p / np.where(ap > 0, ap, 1), 0) * self.omega
            # d|p|/d Re c_k = Re(conj(u) b_k), d|p|/d Im c_k = -Im(conj(u) b_k)... with u = p/|p|
            gre = u.real @ Br + u.imag @ Bi
            gim = -u.real @ Bi + u.imag @ Br
            return float(self.omega @ ap), np.concatenate([gre, gim]) @ null

        best = None
        for seed in range(starts):
            t0 = np.zeros(null.shape[1]) if seed == 0 else np.random.default_rng(seed).normal(size=null.shape[1]) * 0.3
            r = minimize(fg, t0, jac=True, method="BFGS", options={"gtol": 1e-10, "maxiter": 2000})
            if best is None or r.fun < best:
                best = r.fun
        return 1.0 / best


def symmetric_config(z, zdot, alpha=0.7, refine=1):
    """Poles z_i and their antipodes, after a fixed rotation of the sphere that keeps
    every pole away from 0 and infinity.  Returns the Config and the velocity vector."""
    z = np.asarray(z, dtype=complex)
    zdot = np.asarray(zdot, dtype=complex)
    ca, sa = np.cos(alpha), np.sin(alpha)
    rot = (z * ca + sa) / (-z * sa + ca)
    rotdot = zdot / (-z * sa + ca) ** 2
    w = np.concatenate([rot, antipode(rot)])
    wdot = np.concatenate([rotdot, np.conj(rotdot) / np.conj(rot) ** 2])
    return Config(w, refine), wdot
