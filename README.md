# Virtual Polycyclicity of Bounded-Degree Polynomial Crystallographic Groups in All Dimensions

Qian Peng and Peiwei Wu  
December 30, 2026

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
OMP_NUM_THREADS=1 python3 -B -W error verify.py
```

The tests check finite instances of the fixed-point calculations, coset
formulas, matrix estimates, weight calculations and nonlinear examples.
The geometric and infinite-group arguments are proved in the text and
the cited references.

Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).
