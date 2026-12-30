# Virtual Polycyclicity of Bounded-Degree Polynomial Crystallographic Groups in All Dimensions

Qian Peng and Peiwei Wu  
December 30, 2026

For every $n\geq 1$, a group acting properly discontinuously and cocompactly
on $\mathbb{R}^n$ by polynomial diffeomorphisms of uniformly bounded degree
is virtually polycyclic of Hirsch length $n$. Torsion is allowed. The degree
bound is on the entire group. Whether such a bound is automatic remains open.

[The paper](main.pdf) derives a real Levi fixed point on the evaluation
graph and passes to a homogeneous space of the unipotent radical. Chapter 1
also gives bounds on the degree of a polynomial change of coordinates and
an extension to acyclic real loci. Chapters 2–14 prove the dimension estimate
used in the reduction, adapting the argument of
[Peng and Wu on affine crystallographic groups](https://doi.org/10.5281/zenodo.25774978).

## Reproduction

The [LaTeX source](main.tex) includes the bibliography. The
[finite checks](verify.py) use only the Python standard library.

```sh
tectonic main.tex
OMP_NUM_THREADS=1 python3 -IB -W error verify.py
```

The checks cover finite instances of the fixed-point calculations, coset
formulas, matrix estimates, weight calculations and nonlinear examples.
They do not certify the geometric or infinite-group arguments.

Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).
