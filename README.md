# Virtual Polycyclicity of Bounded-Degree Polynomial Crystallographic Groups in All Dimensions

Qian Peng and Peiwei Wu  
December 30, 2026

[Zenodo record for all versions](https://doi.org/10.5281/zenodo.25776886)

For every $n\ge 1$, a group acting properly discontinuously and cocompactly
on $\mathbb R^n$ by polynomial diffeomorphisms of uniformly bounded degree
is virtually polycyclic of Hirsch length $n$. The bound applies to the
whole group. Torsion and finite action kernels are allowed.

The [paper](main.tex) finds a real Levi fixed point on the evaluation
graph and descends through the solvable kernel. Section 3 applies the
[dimension theorem of Peng and Wu](https://doi.org/10.5281/zenodo.25781130)
to the resulting unipotent homogeneous space. The introduction treats
NIL-affine groups. Section 4 gives degree bounds for the change of
coordinates, a criterion for acyclic real loci and a fiberwise test for
bounded degree. It also treats triangular fiber maps over the function
field of the base. The general question of automatic boundedness lies
outside these results.

## Source and checks

The LaTeX source includes the bibliography. The [finite checks](verify.py)
use only the Python standard library. From this directory run

```sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 -IB -W error verify.py
SOURCE_DATE_EPOCH=0 tectonic --only-cached -Z deterministic-mode main.tex
```

The tests check finite instances of the fixed-point calculations, coset
formulas, matrix estimates, weight calculations and nonlinear examples.
The geometric and infinite-group arguments are proved in the text and
the cited references.

The build command assumes a populated Tectonic cache. The finite checks
raise an exception on failure even when Python optimization is enabled.

## Auslander-lean4-stage1-v111.tar.gz

The accompanying archive contains a partial Lean 4 formalization.
It proves Lemma B.2 on filtered products and Lemma C.1 on the support
Gram matrix. It includes special cases and intermediate results for
the reduction and the degree estimates. The main theorem, its NIL-affine
corollary and the dimension theorem of Peng and Wu are unproved in Lean.

To check the archive offline, start in this directory with the archive
beside it. Use a fresh extraction directory.

```sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
shasum -a 256 -c SHA256SUMS.txt
mkdir ../auslander-stage1
tar -xzf ../Auslander-lean4-stage1-v111.tar.gz -C ../auslander-stage1
paper="$PWD/main.tex"
(cd ../auslander-stage1 && shasum -a 256 -c SHA256SUMS &&
  python3 -IB -W error check_scope.py "$paper")
```

The archive's SCOPE.md identifies the hypotheses and remaining steps for
each statement. Its README describes how to reproduce the two recorded
builds. The offline checks verify file integrity and statement inventories
without running a proof checker.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.

Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).
