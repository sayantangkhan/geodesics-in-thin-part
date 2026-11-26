{
  description = "Statistical convex-cocompactness paper: LaTeX build environment";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
  };

  outputs = { self, nixpkgs }:
    let
      systems = [ "aarch64-darwin" "x86_64-darwin" "x86_64-linux" "aarch64-linux" ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});

      # TeX Live with everything the paper needs, on top of scheme-medium.
      texFor = pkgs: pkgs.texliveMedium.withPackages (ps: with ps; [
        latexmk
        # bibliography
        biblatex
        biber
        logreq
        # packages loaded by mathpreamble.sty / main.tex
        datetime
        fmtcount
        todonotes
        marginnote
        bbm
        bbm-macros
        tikz-cd
        ps.import
        xifthen
        ifmtarg
        pdfpages
        transparent
        mathtools
        thmtools
        showlabels
        ulem
      ]);
    in
    {
      devShells = forAllSystems (pkgs: {
        default = pkgs.mkShell {
          packages = [ (texFor pkgs) ];
        };
      });

      # `nix build` produces result/main.pdf (sandboxed, reproducible build).
      packages = forAllSystems (pkgs: {
        default = pkgs.stdenvNoCC.mkDerivation {
          name = "statistical-convex-cocompactness";
          src = pkgs.lib.cleanSourceWith {
            src = ./.;
            filter = path: type:
              let base = baseNameOf path; in
              !(builtins.elem base [ "build" "lean" "external-paper" "result" ".git" ]);
          };
          nativeBuildInputs = [ (texFor pkgs) ];
          buildPhase = ''
            export HOME=$TMPDIR
            export SOURCE_DATE_EPOCH=${toString self.lastModified or 0}
            latexmk main.tex
          '';
          installPhase = ''
            mkdir -p $out
            cp build/main.pdf $out/
          '';
        };
      });
    };
}
