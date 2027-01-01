# Virtual Polycyclicity of Bounded-Degree Polynomial Crystallographic Groups in All Dimensions

Qian Peng and Peiwei Wu  
First published 30 December 2026 (2026-12-30). Manuscript revised 1 January 2027 (2027-01-01).

[Zenodo record for all versions](https://doi.org/10.5281/zenodo.25776886)

The release metadata refers to version 1.2.0. The date on the manuscript
identifies the revision of the text.

For every $n\ge 1$, a group acting properly discontinuously and cocompactly
on $\mathbb R^n$ by polynomial diffeomorphisms of uniformly bounded degree
is virtually polycyclic of Hirsch length $n$. The bound applies to the
whole group. Torsion and finite action kernels are allowed.

The [manuscript](main.tex) constructs a real Levi fixed point on the
evaluation graph and descends through the solvable kernel. Sections 4–16
give the dimension argument on unipotent homogeneous spaces, adapting
the authors’ [work on the affine conjecture](https://doi.org/10.5281/zenodo.25818633).
Appendix B gives the sharp universal index for faithful actions. The bibliography is in the source.

The introduction deduces the NIL-affine result. Section 17 treats the
degrees of the coordinate changes, acyclic real loci, closed stabilizers
in nilpotent groups and actions preserving a coordinate projection.
In the last case the base image acts properly
discontinuously exactly when the kernel acts cocompactly on one fiber.
Under this condition, it suffices to bound degrees on the base and for
the kernel on one fiber over a point whose coordinates are algebraically
independent over a countable field of definition.

For plane fibers with infinite kernel and a bounded-degree base image,
it suffices to bound the degrees of the powers of each kernel element
separately on one such fiber, even when the base action is not proper.
In dimension three the degree bound is automatic for polynomial
crystallographic actions preserving a coordinate projection onto either
a line or a plane, even when the base action is not proper. Conversely,
in this dimension bounded degree is equivalent to the existence of such
a projection after polynomial conjugacy and passage to finite index.
Equivalently in dimension three, the entire action is polynomially
conjugate to an affine action. Automatic
boundedness for arbitrary polynomial crystallographic actions remains
outside the scope of these results.

## Finite checks

The [Python program](verify.py) uses the standard library. From this directory run

```sh
python3 -I -B -W error verify.py
```

The checks cover finite-field and coset formulas, representation costs,
permutation identities, matrix estimates, support Gram matrices, and
examples of the coordinate, gauge and index calculations. They include
both prefix-rank formulas for all 15,017 ordered permutation pairs through
five slots and all eight reduced-power configurations through nine slots.
The proofs of the general statements are in the manuscript. Its section
on finite checks describes which computations the program tests.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, verification scripting, and manuscript drafting.

Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).
