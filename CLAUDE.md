# Statistical convex cocompactness paper fix project

## Goals

1. Determine the mathematical issues present in the paper whose source code is this repo.
2. Use the attached draft of a external paper by different authors to determine if the gaps in this paper can be fixed.
3. If a fix is proposed, use the lean/ directory to partially formalize the proposed fix, i.e. assuming the results we already know as axiom/sorry/hypotheses, verify the claimed fix works.
4. Once a fix has been found, assist the human author in editing the paper to incorporate that fix.

## Conventions

1. Set up a latexmk environment in this repo via nix flakes (the machine has nix available: ask the user for any nix specific details).
2. Edit the gitignore to not include the draft of the external paper, as well as not commit any large Lean artifacts. Just source code for the lean and latex code.
3. This machine already has a Lean toolchain, so use that, rather than pulling it in via flakes.
4. The external paper is a pdf: in case referring to contents of a pdf paper is difficult or ttricky, use an intermediate representation of its sections/theorems/proof techniques if needed.
