# Intrinsic Geometry of Profile Bodies — Lean 4

**Paper on Zenodo** · [Tsuff Bismuth, *Intrinsic Geometry of Profile Bodies: Recognition and Quantitative Extension*, version 4](https://doi.org/10.5281/zenodo.25323263)

For canonical profile bodies, a family of named dyadic shifts determines metric completeness up to isomorphism exactly when the family is infinite. The proof constructs a single pair of separable spaces that works for every finite choice of shifts.

[Lean source](IntrinsicBodiesV3.lean) · [Verification transcript](Verification-v4-Lean.txt)

The proof file retains its version 3 name. Version 4 of the paper preserves the mathematical statements and numbering.

## Reproduce the verification

From a Linux shell with Git and elan installed, run the following commands. The project pins Lean and Mathlib to v4.19.0.

```bash
git clone https://github.com/tsuff10-max/intrinsic-profile-bodies-lean.git
cd intrinsic-profile-bodies-lean
lake update
lake exe cache get
bash check.sh
```

For an existing matching Lean installation with the compiled Mathlib package and dependencies already on LEAN_PATH, run `bash check.sh --preconfigured`. The included transcript used this latter mode in a clean directory with no local compiled proof files. The check prints the source SHA-256, rejects proof holes and selected trust escapes, treats warnings as errors, and checks the output of 16 transitive axiom queries. The dependencies reported are propositional extensionality, classical choice and quotient soundness.

## Reading the formal statements

All declaration names below are in the `Shift` namespace.

* Body represents a lower boundary, ordered numerically. reverse_epi proves that inclusion reverses this order. flat_iff, epi_meet, iso_meet, epi_shift and maximal_iff connect finite generation, intersection, translation and maximality with the geometric description. Iso retains the entire body carrier even when no shifts are named.
* Proposition 4.2. Probe.completeness proves both directed-family criteria for canonical metric systems. Probe.unique proves uniqueness when arbitrarily small radii occur. Probes use triples of a point, a multiplier and a scale. All comparisons use actual epigraph inclusions.
* Theorem 5.1. threshold gives the cycle of implications. sharp and rigid_iff state the two equivalences. pts is a bijection, so its isometry is surjective. Quantification is over nonempty metric spaces in Lean's Type 0. The index set is an arbitrary subset of the natural numbers, including the empty set.
* same_pair, proper_pair and separable_pair give a fixed proper dense subspace of a complete space, its incompleteness, both separabilities and the isomorphisms for every finite reduct. Both subspaces inherit the sup metric from bounded sequences. The closure equality together with completeness expresses the completion property. The isomorphism may depend on the finite set.
* Corollary 5.5. Term and Formula encode finitary first-order syntax with separate unary shift symbols. Formula.sat interprets equality, inclusion, falsity, implication and universal quantification. elementary compares validity for all assignments, including sentences. no_theory rules out axiomatization by any set of these formulas.

## Proof choices and scope

The infinite case uses distance comparisons directly. The finite case uses endpoint boxes and a periodic change of coordinates. The coordinates start at zero, so the ramp test uses j+1. Positive weights of total mass 1/2 are constructed by normalizing a geometric family over an injection into the naturals. The periodic bump convention allows a common additive offset compared with the paper. The formal proof establishes the required existence independently of the particular enumeration or normalization in print.

This is a formalization of these results for canonical metric systems. It does not certify the abstract recognition and independence arguments, the quantitative extension sections, the separate step-isometry discussion, the bibliography or priority claims.
