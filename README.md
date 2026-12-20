<div align="center">

# Brauer and Tate–Shafarevich groups in constant field extensions

*Uniform mean bounds and square-summable fluctuations under positive-characteristic divisor Tate and function-field BSD — 21-page paper & Lean 4 formalization*

</div>

## 协作说明 / Credits

> 本仓库的 21 页零警告论文与 94 个 Lean 4 文件（8,307 行，601 条核验证明，1,408 条内核重放声明）由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成。
>
> *Completed jointly by **Gemini 4 Neon** and **GPT-6.3 Astra**: a 21-page warning-free paper and 94 Lean 4 files (8,307 lines, 601 audited proofs, 1,408 kernel-replayed declarations).*

**Unrefereed AI-collaborative preprint.** No priority claim is implied.

The two geometric hypotheses are kept completely separate:
- **Theorem 1 & Corollary 1 (Smooth projective surfaces & elliptic surfaces):** assume the divisor Tate conjecture over every finite constant-field extension (via the Artin–Tate formula, covering the full cohomological Brauer group including its $`p`$-primary part and allowing geometric Néron–Severi torsion and non-reduced Picard schemes).
- **Theorem 2 (General abelian varieties over global function fields):** assumes the full Birch and Swinnerton-Dyer formula over every constant-field extension (covering the full Tate–Shafarevich group including its $`p`$-primary part, arbitrary bad reduction, and nonzero constant trace $`A_0`$).
- The global square-summable and tail bounds use the unit-modulus-conjugate specialization of Bilu–Gun–Hong ([arXiv:2108.09857v5](https://arxiv.org/abs/2108.09857v5), Proposition 8.1(2)). The mean bounds, dyadic exception counts, elliptic simultaneous-variation convergence, and both finite-order / zero-exponent boundary theorems are completely independent of Bilu–Gun–Hong. Both the totient-weighted and ordinary Gál GCD sum bounds are proved inline (and inside Lean 4.24.0).
- These estimates concern constant-field extensions and leave open the fixed-field quadratic-twist lower limit in Hindry–Pacheco Conjecture 1.7.

---

## Quick links

- **Paper (PDF, 21 pages A4):** [`paper/main.pdf`](paper/main.pdf)
- **Paper (LaTeX source):** [`paper/main.tex`](paper/main.tex) · [`paper/README.md`](paper/README.md)
- **Lean 4.24.0 formalization:** [`lean/README.md`](lean/README.md) · [`lean/Conventions.lean`](lean/Conventions.lean) · [`lean/Check.lean`](lean/Check.lean) · [`lean/Kernel.lean`](lean/Kernel.lean) · [`lean/verify.log`](lean/verify.log)

---

## Main results

Extend the constant field from $`\mathbb{F}_q`$ to $`\mathbb{F}_{q^n}`$ ($`n \ge 1`$). Write $`B_n`$ for the order of the full Brauer or Tate–Shafarevich group (including its characteristic-$`p`$ primary subgroup), and $`J_n`$ for the intersection discriminant or normalized regulator. We bound both fluctuations simultaneously via

```math
E_n = |\log_q B_n - n a| + |\log_q J_n|, \qquad C = 2 + b + |a| + \log_q W, \qquad \mathcal{L}(C) = 1 + \log\log(3C),
```

with **absolute** explicit constants independent of the ground field $`\mathbb{F}_q`$, characteristic $`p`$, geometric object, and extension degree $`n`$:

### Theorem 1 (Surfaces with geometric torsion)

For a smooth projective geometrically connected surface $`S/\mathbb{F}_q`$ with $`b = b_2(S)`$, $`a = \chi(\mathcal{O}_S) - 1 + \dim \mathrm{Pic}^0_{S/\mathbb{F}_q, \mathrm{red}}`$, $`W = \#\mathrm{NS}(S_{\overline{\mathbb{F}}_q})_{\mathrm{tors}}`$, $`B_n = \#\mathrm{Br}(S_{\mathbb{F}_{q^n}})`$, and $`J_n = |\det \mathrm{NS}(S_{\mathbb{F}_{q^n}})|`$ (on the free quotient), assuming divisor Tate over every finite extension:

```math
\sum_{1 \le n \le M} E_n \le 34 M C^2 \quad (M \ge 1), \qquad \sum_{n \ge 1} \left(\frac{E_n}{n C}\right)^2 \le 10^{11} C \sqrt{\mathcal{L}(C)} \le 10^{11} C \mathcal{L}(C)^2,
```

```math
\sum_{n > m} \left(\frac{E_n}{n C}\right)^2 \le 10^{52} C^{10} m^{-7/8} \quad (m \ge 1),
```

so the tail past $`Y(C) = \lceil C^{16} \rceil`$ is at most $`10^{52}/C^4`$. For every $`\varepsilon > 0`$, the set $`\mathcal{B}_\varepsilon = \{n \ge 1 : E_n > \varepsilon n C\}`$ satisfies

```math
\#(\mathcal{B}_\varepsilon \cap (M, 2M]) \le \frac{68 C}{\varepsilon}, \qquad \#\mathcal{B}_\varepsilon \le \frac{10^{11} C \sqrt{\mathcal{L}(C)}}{\varepsilon^2}.
```

### Corollary 1 (Non-isotrivial elliptic curves over $`\mathbb{F}_q(t)`$)

For $`p \ge 5`$ and any non-isotrivial $`E/\mathbb{F}_q(t)`$ with $`d = \deg \omega_E > 0`$, the bounds hold with $`B_n = \#\mathrm{Sha}(E/\mathbb{F}_{q^n}(t))`$ (including the $`p`$-primary subgroup), $`b = 12d - 2`$, $`a = d - 1`$, and $`C = 13d - 1`$. Along any sequence with $`d \to \infty`$ and $`M/d \to \infty`$, $`\log \#\mathrm{Sha}(E/\mathbb{F}_{q^n}(t)) / (nd \log q) \to 1`$ in proportion on $`(M, 2M]`$ even as $`E`$ and $`q`$ vary simultaneously (and when $`d = 1`$, $`E_n \le 10 \log_q 2`$ pointwise for every $`n`$).

### Theorem 2 (Abelian varieties over global function fields)

For any abelian variety $`A`$ over $`K = \mathbb{F}_q(X)`$ ($`X`$ smooth projective geometrically connected of genus $`g`$, constant trace $`A_0 = \mathrm{Tr}_{K/\mathbb{F}_q}(A)`$), assuming full BSD over every constant-field extension $`K_n = \mathbb{F}_{q^n}(X)`$, the **exact same uniform inequalities** hold with $`b = \deg P`$ (numerator degree of the full Hasse–Weil $`L`$-function), $`a = \deg \omega_A + (\dim A)(g - 1) + \dim A_0`$, $`B_n = \#\mathrm{Sha}(A/K_n)`$ (including the $`p`$-primary subgroup), $`J_n = \mathrm{Reg}(A/K_n)/(n\log q)^{r_n}`$, and $`W = P_\Phi T`$ (the product of geometric component-group orders and the torsion orders of the geometric Lang–Néron quotients of $`A`$ and $`A^\vee`$).

### Corollary 2 (BGH-free boundary regimes)

When $`a = 0`$, every normalized root has finite order and $`E_n \le 2C`$ pointwise, giving global $`L^2`$ sum $`\le 4\zeta(2)`$ and forcing every $`\varepsilon`$-exception to satisfy $`n < 2/\varepsilon`$. Whenever all normalized roots have finite order (for any $`a`$), the global $`L^2`$ sum is $`\le 562 \zeta(2) C`$ and the tail past $`m`$ is $`\le 562 C^4 / m`$, without using Bilu–Gun–Hong.

---

## Proof overview

- **Joint cyclotomic integer evaluation & strengthened GCD sum:** Near-unit hits of normalized Frobenius eigenvalues are charged jointly through cyclotomic polynomials $`\Phi_h`$ (scaling by $`\varphi(h)`$ rather than $`h`$). Combining a local weighted Schur test ($`v_i = (1 - 1/p)^{[i>0]}(2 - 1/p)^{-i}`$) at small primes with a rectangular estimate at large primes yields a self-contained totient-weighted GCD sum bound strengthening the global $`L^2`$ rate from $`C \mathcal{L}(C)^2`$ to $`C \sqrt{\mathcal{L}(C)}`$ without invoking Gál's theorem externally.
- **Integral Ramanujan projections & lattice descent:** On the free geometric lattice equipped with the Frobenius isometry $`F`$, the exact-order-$`h`$ projection satisfies $`h e_h = \sum_{j=0}^{h-1} c_h(j) F^j`$ (with integral Ramanujan sums $`c_h(j)`$), bounding the saturated sublattice index by $`h^{r_h}`$, yielding block and active determinant bounds and a pure $`O(C)`$ lattice energy bound without any $`\log\log`$ loss. Torsion descent and constant-trace $`L`$-factor cancellation are handled uniformly without losing a rank factor.
- **Worked characteristic-3 check (Section 10):** For $`E : y^2 = x^3 - x`$ over $`\mathbb{F}_3`$, on $`E \times E`$ (and the constant curve over $`\mathbb{F}_{3^n}(E)`$), $`(D_n, B_n) = (3, 4 \cdot 3^{n-1})`$ for odd $`n`$ and $`(9, 3^{n-2})`$ for even $`n`$, showing the entire linear logarithmic main term comes from the $`3`$-primary subgroup.

---

## Lean 4.24.0 formalization & verification scope

- **Repository layout (`lean/`):** 100 files total — **94 Lean source files** (**8,307 lines**), comprising 91 `Fluct/` proof modules, `Conventions.lean`, `Check.lean`, and `Kernel.lean`, plus `verify.ps1`, `files.sha256`, `verify.log`, `lean-toolchain`, `.gitattributes`, and `README.md`.
- **Transparent external boundary (`lean/Conventions.lean`):**
  - `Fluct.Standard.surface_bounds` / `elliptic_bounds` take `SurfaceInputs` (Weil integrality and weights, nondegenerate Frobenius-invariant pairing, divisor Tate, and Artin–Tate) plus `BiluGunHong` (only for the global $`L^2`$ / tail bounds; `surface_mean`, `elliptic_mean`, `elliptic_convergence`, `surface_finite_order`, and `surface_zero` do not use `BiluGunHong`).
  - `Fluct.Standard.abelian_bounds` takes `BSDInputs` (numerator, trace weights, Lang surjectivity on the trace, geometric component specialization, integral height pairing on identity-component points, and the leading $`L`$-value limit) plus `BiluGunHong` (`abelian_mean`, `abelian_finite_order`, `abelian_zero` do not use `BiluGunHong`).
  - Proved directly inside Lean 4.24.0 against Mathlib `v4.24.0`: Galois-stable integer evaluation, simultaneous cyclotomic evaluation, Dirichlet approximation & circular distance bounds, rational separation, Ramanujan integral projections & saturated block index/determinant inequalities, exact $`\zeta(2)`$ GCD identities, both totient-weighted and ordinary Gál bounds (`Fluct/Gal.lean`), divisor-moment tail bounds (`Fluct/DivisorMoment.lean`), torsion descent, regulator basis comparison, trace $`L`$-factor cancellation, BGH-free finite-order & zero-exponent theorems, and explicit algebraic test models (`TorsionExample`, `BSDExample`).
- **Kernel & integrity checks:**
  - Verified from a fresh empty directory under **Lean 4.24.0** and **Mathlib v4.24.0** with `--trust=0 -DwarningAsError=true`, zero `sorry`, zero custom `axiom`, zero `native_decide`, and zero forbidden tokens.
  - All **601** named proofs checked in `Check.lean` depend only on subsets of `[propext, Classical.choice, Quot.sound]`.
  - `Kernel.lean` replays all **1,408** distinct project declarations (**1,081** theorem entries, **6** verified identical repeats) via `Lean.Environment.replay` at trust level 0.
  - All **99** relative-path SHA-256 entries in [`lean/files.sha256`](lean/files.sha256) and the full [`lean/verify.log`](lean/verify.log) (`115,726` bytes) match byte-for-byte across clean rebuilds.

### Reproducing locally

**Paper (Tectonic):**

```sh
cd paper
SOURCE_DATE_EPOCH=1797724800 tectonic --outdir out main.tex
```

**Lean 4.24.0 formalization** (requires PowerShell 7 or Windows PowerShell 5.1, Lean `4.24.0`, and compiled Mathlib `v4.24.0` on `LEAN_PATH`):

```powershell
cd lean
./verify.ps1 -HashesOnly
./verify.ps1
```

See [`lean/README.md`](lean/README.md) for full options and declaration map.

---

## Key references

- Y. Bilu, S. Gun, and H. Hong, *Uniform explicit Stewart's theorem on prime factors of linear recurrences*, [arXiv:2108.09857v5](https://arxiv.org/abs/2108.09857v5), Proposition 8.1(2).
- B. Conrad, *Chow's $`K/k`$-image and $`K/k`$-trace, and the Lang–Néron theorem*, Enseign. Math. (2) **52** (2006), 37–108.
- T. H. Geisser, *Brauer and Néron–Severi groups of surfaces over finite fields*, [arXiv:2401.03709v1](https://arxiv.org/abs/2401.03709v1).
- T. H. Geisser and T. Suzuki, *A Weil-étale version of the Birch and Swinnerton-Dyer formula over function fields*, J. Number Theory **208** (2020), 367–389.
- R. Griffon, *A Brauer–Siegel theorem for Fermat surfaces over finite fields*, J. London Math. Soc. **97** (2018), 523–549.
- M. Hindry and A. Pacheco, *An analogue of the Brauer–Siegel theorem for abelian varieties in positive characteristic*, Moscow Math. J. **16** (2016), 45–93.
- M. Lewko and M. Radziwiłł, *Refinements of Gál's theorem and applications*, [arXiv:1408.2334v1](https://arxiv.org/abs/1408.2334v1).
- C. Liedtke, *Arithmetic moduli and lifting of Enriques surfaces*, [arXiv:1007.0787v2](https://arxiv.org/abs/1007.0787v2); *The Picard rank of an Enriques surface*, [arXiv:1606.01771v2](https://arxiv.org/abs/1606.01771v2).
- J. S. Milne, *On a conjecture of Artin and Tate*, Ann. of Math. (2) **102** (1975), 517–533 (with author's addendum on characteristic two).
- M. Schütt and T. Shioda, *Elliptic surfaces*, [arXiv:0907.0298v3](https://arxiv.org/abs/0907.0298v3).
- D. Ulmer, *Elliptic curves over function fields*, [arXiv:1101.1939v1](https://arxiv.org/abs/1101.1939v1), Lecture 3; *On the Brauer–Siegel ratio for abelian varieties over function fields*, Algebra Number Theory **13** (2019), 1069–1120.
- OpenAI, *The Tate conjecture for divisors in positive characteristic*, Dec 19, 2026 ([`openai/math`](https://github.com/openai/math), commit `25d68c071b48`, Theorems 1.1 and 1.2).
