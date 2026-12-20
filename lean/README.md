# Uniform fluctuations in constant field extensions

Lean 4.24.0 and Mathlib v4.24.0. This development proves the deductions from explicit arithmetic and geometric data in the [paper](../paper/main.pdf). All declarations are in the namespace `Fluct` or its subnamespaces. The two verification commands live outside that namespace.

## Statements

Start with [Conventions.lean](Conventions.lean). The propositions in `Standard.Article` use positive degrees, real endpoints, standard base-$q$ logarithms and set cardinalities. Put $\mathcal L(C)=1+\log\log(3C)$. The bounds include

$$
\sum_{1\le n\le M} E_n \le 34 M C^2,\qquad
\sum_{n\ge1}\left(\frac{E_n}{nC}\right)^2
\le 10^{11} C\sqrt{\mathcal L(C)} \le 10^{11} C\mathcal L(C)^2 .
$$

For every positive integer $m$ the square sum beyond $m$ is at most $10^{52}C^{10}/m^{7/8}$. At $m=\lceil C^{16}\rceil$ this gives $10^{52}/C^4$. For $E_n>\varepsilon n C$ the dyadic count is at most $68C/\varepsilon$ and the global count at most $10^{11}C\sqrt{\mathcal L(C)}/\varepsilon^2$.

| Result | Main declarations |
| --- | --- |
| Surfaces with geometric torsion | `Standard.surface_bounds`, `surface`, `surface_mean`, `trivial_torsion` |
| Elliptic surfaces | `Standard.elliptic_bounds`, `elliptic_mean`, `degree_one_point`, `elliptic_convergence` |
| General abelian varieties | `Standard.abelian_bounds`, `abelian`, `abelian_mean` |
| All normalized roots of finite order | `Standard.surface_finite_order`, `Standard.abelian_finite_order` |
| Vanishing main exponent | `surface_zero`, `abelian_zero`, `separated_roots` |
| Common estimate | `control_of_law`, `Control.results`, `global_tail_uniform`, `global_constant` |

The natural-index series in `Results` has zero term at index zero. `Standard.of_results` proves the shift to $n=1,2,\ldots$ and the equivalence of the dyadic sets. The nonnegative size functions are required to be positive at positive degrees. The code uses natural-valued cardinalities for finite groups. Finiteness belongs to the geometric input where such a cardinality represents an actual Brauer or Tate–Shafarevich group.

## Precise boundary

* [SurfaceInputs](Fluct/Surface.lean) receives the normalized reciprocal roots, the Frobenius-equivariant quotient of geometric divisor classes by finite torsion, the intersection pairing and the full Brauer orders. Its fields express Weil integrality and weights, nondegeneracy, invariance, finite order on the free lattice, divisor Tate, positivity and Artin–Tate. `Standard.artin_iff` uses a product over the nonvanishing factors. `Standard.intersection_det` identifies the discriminant on an arithmetic basis. `artin_correction` accounts for a non-reduced Picard scheme. The elliptic specialization uses the geometric invariants and the Brauer–Tate–Shafarevich identification supplied in the paper.
* [BSDInputs](Fluct/BSD.lean) receives the numerator, trace weights, trace point counts on both sides, Lang surjectivity on the trace, finite order on both free quotients, the height pairing, arithmetic rank, positivity and the leading value of the full $L$-function. [Tower](Fluct/Tower.lean) supplies the point groups, quotient maps, finite geometric torsion, finite generation of the free quotients and the group of all geometric components with equivariant specialization. [HeightInputs](Fluct/DegreePair.lean) requires integral degrees on points specializing to zero on the first side. [Regulator](Fluct/Regulator.lean) specifies the determinant on arithmetic bases in natural logarithmic units. [Standard.fullValue_iff](Fluct/LFunction.lean) identifies the real limit used in the code with the absolute value of the complex rational function divided by the rank power of $s-1$.
* [BiluGunHong](Fluct/BGH.lean) is the unit-modulus-conjugate specialization of [Proposition 8.1(2)](https://arxiv.org/pdf/2108.09857v5#page=16). [Standard.primitive_height](Fluct/PrimitiveHeight.lean) identifies the least positive leading coefficient with that of a primitive polynomial of minimal degree. The finite mean, dyadic estimates, finite-order and zero-exponent results have no dependence on this proposition.
* The geometric origins of these data, including the separate [divisor Tate](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/FunctionFieldBSD/Comparator.lean#L57-L98) and [function field BSD](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/FunctionFieldBSD/Comparator.lean#L18-L55) results, are external to this development. There is no import of that code. The proofs here start with the listed data, so the dependency report for a conditional theorem does not certify its hypotheses.

The proofs include Galois-stable integer evaluation, simultaneous cyclotomic evaluation, the Dirichlet argument, rational separation, integral projections and the lattice index and determinant estimates. The two GCD sum bounds are proved in [Gal.lean](Fluct/Gal.lean) via local inequalities and finite products. The tail uses [divisor moments](Fluct/DivisorMoment.lean). The arithmetic proofs include the descent obstruction, both fixed lattice indices, the normalized determinant and trace cancellation. [TorsionExample](Fluct/TorsionExample.lean) and [BSDExample](Fluct/BSDExample.lean) give explicit algebraic models satisfying the interfaces. No claim of geometric realization of those test data is needed.

## Independent verification

Use the pinned Lean compiler with a prebuilt Mathlib of the same version. Supply the compiled library directories of Mathlib and its package dependencies in `LEAN_PATH`, using the platform path separator. Exclude earlier builds of these proofs. The script can also take `-Lean` and `-MathlibPath` explicitly. No package resolution or network access is performed.

From this directory, with either PowerShell 7 or Windows PowerShell 5.1, run one of

```powershell
pwsh -NoProfile -File ./verify.ps1
powershell -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1
```

* `-HashesOnly` checks the complete relative inventory without launching Lean. The manifest covers every file in this directory except itself. Preserve UTF-8 and LF on checkout.
* The default command first checks SHA-256, then compiles all 92 proof modules in dependency order with `--trust=0 -DwarningAsError=true`. It uses an empty temporary directory in the sibling `work` directory and removes its own build products. It requires write access there. `-Threads` controls Lean's thread count.
* [Check.lean](Check.lean) prints input definitions, selected statements and the dependency lists of all 601 named lemmas and theorems. The script checks name, count, order and allowed principles against the sources.
* [Kernel.lean](Kernel.lean) reads the proof modules, loads only their library dependencies into a new environment at trust level zero and replays 1,408 distinct declarations. It compares the types, level parameters and proof terms of the six repeated theorem entries. The union of foundations must be exactly `propext`, `Classical.choice` and `Quot.sound`.
* Verification compares the complete normalized transcript byte for byte with [verify.log](verify.log) and checks [files.sha256](files.sha256) again. The maintainer option `-Refresh` regenerates these two files after a successful run. Use the default command for an independent check.
