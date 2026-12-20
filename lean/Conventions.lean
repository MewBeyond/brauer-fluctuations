import Fluct.BSDExample
import Fluct.BlockCriterion
import Fluct.ComplexRoots
import Fluct.Constants
import Fluct.FiniteOrder
import Fluct.LFunction
import Fluct.PrimitiveHeight
import Fluct.Ratio
import Fluct.SingleLog
import Mathlib.Analysis.SpecialFunctions.Log.Base

open Module Finset Real
open scoped Classical

noncomputable section
namespace Fluct.Standard

/-- Direct statement with positive indices, real endpoints and ordinary set cardinality. -/
structure Article (C : ℝ) (E : ℕ → ℝ) : Prop where
  complexity : 2 ≤ C
  nonnegative : ∀ n > 0, 0 ≤ E n
  mean : ∀ M : ℝ, 1 ≤ M → ∑ n ∈ Icc 1 ⌊M⌋₊, E n ≤ 34*M*C^2
  converges : Summable (fun i : ℕ => (E (i+1) / ((↑(i+1 : ℕ):ℝ)*C))^2)
  square : (∑' i : ℕ, (E (i+1) / ((↑(i+1 : ℕ):ℝ)*C))^2) ≤
    10^11 * (C * √(1 + log (log (3*C))))
  baseline : (∑' i : ℕ, (E (i+1) / ((↑(i+1 : ℕ):ℝ)*C))^2) ≤
    10^11 * (C * (1 + log (log (3*C)))^2)
  tail : (∑' n : ℕ, if ⌈C^16⌉₊ < n then (E n / (n*C))^2 else 0) ≤
    10^52 / C^4
  anyTail : ∀ m : ℕ, 0 < m →
    (∑' n : ℕ, if m < n then (E n / (n*C))^2 else 0) ≤ 10^52 * C^10 / (m:ℝ)^(7/8:ℝ)
  dyadic : ∀ ε M : ℝ, 0 < ε → 1 ≤ M →
    let A := {n : ℕ | M < n ∧ (n:ℝ) ≤ 2*M ∧ E n > ε*n*C}
    A.Finite ∧ (A.ncard:ℝ) ≤ 68*C/ε
  global : ∀ ε : ℝ, 0 < ε →
    let A := {n : ℕ | 0 < n ∧ E n > ε*n*C}
    A.Finite ∧ (A.ncard:ℝ) ≤ 10^11 * (C * √(1 + log (log (3*C)))) / ε^2

theorem of_results {C : ℝ} {E : ℕ → ℝ} (h : Results C E) : Article C E := by
  have ht := h.converges.tsum_eq_zero_add
  rw [zero_summand,zero_add] at ht
  have hp : 0 < C := lt_of_lt_of_le (by norm_num) h.complexity
  have he : globalConstant * shape C ≤ 10^11 * (C * √(1 + log (log (3*C)))) :=
    mul_le_mul_of_nonneg_right global_constant (by unfold shape; positivity)
  refine ⟨h.complexity,fun i _ => h.positive i,h.mean,(summable_nat_add_iff 1).mpr h.converges,
    (ht.symm.le.trans h.square).trans he,(ht.symm.le.trans h.baseline).trans
      (mul_le_mul_of_nonneg_right global_constant (by positivity)),h.tail,h.anyTail,?_,
    fun ε hε => ⟨(h.globalCount ε hε).1,(h.globalCount ε hε).2.trans
      (div_le_div_of_nonneg_right he (sq_nonneg _))⟩⟩
  intro ε M he hm
  have hu : dyadic C E ε M = {n : ℕ | M < n ∧ (n:ℝ) ≤ 2*M ∧ E n > ε*n*C} := by
    ext n
    exact ⟨fun hn => ⟨hn.2.1,hn.2.2,hn.1.2⟩,
      fun hn => ⟨⟨Nat.cast_pos.mp (lt_trans (one_pos.trans_le hm) hn.1), hn.2.2⟩,hn.1,hn.2.1⟩⟩
  have hc := h.dyadicCount ε M he hm
  rw [hu] at hc
  exact hc

variable {G M : Type*} [AddCommGroup G] [AddCommGroup M]
  {F : End ℤ G} {H : End ℤ M} {b q : ℕ} {z : Fin b → AC}
  {d : Equivariant F H} {P : Pair M M} {B : ℕ → ℕ}

theorem artin_iff {a : ℝ} : ArtinTate q z a d P B ↔
    ∀ n > 0, (B n:ℝ) * surfaceDisc d P n =
      (q:ℝ)^((n:ℝ)*a) * (d.torsionCount n:ℝ)^2 * removed z n := by
  simp only [ArtinTate,omitted_product]

variable [IsAddTorsionFree M] [Module.Finite ℤ M] [Finite (LinearMap.ker d.π)]

omit [Module.Finite ℤ M] in
theorem surface_torsion (n : ℕ) (x : fixed F n) :
    d.down n x = 0 ↔ ∃ k : ℕ, 0 < k ∧ k • x = 0 := by
  haveI : Finite (LinearMap.ker (d.down n)) := Finite.of_equiv _ (d.kernelSwap n).symm
  exact Equivariant.kernel_torsion (d.down n) x

theorem intersection_det {a : ℝ} (s : SurfaceInputs q z a d P B)
    (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (u : Basis ι ℤ (d.recovered n)) :
    surfaceDisc d P n = (Matrix.of fun i j =>
      P ((u i).val.val) ((u j).val.val)).det.natAbs := by
  have h := fixed_nondeg s.invariant s.periodic s.periodic s.hodge n
  exact disc_matrix (h.pull (d.full n) (d.full n)) u u

theorem surface_bounds {χ : ℤ} {pic : ℕ} (hbg : BiluGunHong)
    (s : SurfaceInputs q z (artinExponent χ pic) d P B) :
    Article (2 + b + |(χ:ℝ) - 1 + pic| + logb q (Nat.card (LinearMap.ker d.π)))
      (fun n => |logb q (B n) - n * ((χ:ℝ) - 1 + pic)| + logb q (surfaceDisc d P n)) :=
  of_results (surface hbg s)

omit [Finite (LinearMap.ker d.π)] in
theorem elliptic_bounds [Subsingleton (LinearMap.ker d.π)] {k : ℕ} (hbg : BiluGunHong)
    (hk : 0 < k) (he : b+2 = 12*k)
    (s : SurfaceInputs q z (artinExponent k 0) d P B) :
    Article (13*(k:ℝ)-1) (fun n =>
      |logb q (B n) - n * ((k:ℝ)-1)| + logb q (surfaceDisc d P n)) :=
  of_results (elliptic hbg hk he s)

theorem surface_finite_order {a : ℝ} (s : SurfaceInputs q z a d P B) (ht : AllRoots z) :
    PeriodicResults (complexity q b a d.kernelSize) (surfaceError q a B (surfaceDisc d P)) := by
  obtain ⟨_,hc⟩ := surface_control s
  exact periodic_results hc ht

variable {X Y : Tower} {f : ℕ} {γ : Fin (2*f) → ℂ} {T : Fibres X}
  {Q : RealPair X.lattice Y.lattice} {Reg : ℕ → ℝ}

theorem abelian_bounds {dimension genus : ℕ} {degree : ℤ} (hbg : BiluGunHong)
    (s : BSDInputs q z γ (lieEuler dimension genus degree) T Q B Reg) :
    let a := (degree:ℝ) + dimension * ((genus:ℝ)-1) + f
    Article (2 + b + |a| + logb q ((T.size:ℝ) * ↑(X.geometricTorsion * Y.geometricTorsion)))
      (fun n => |logb q (B n) - n*a| +
        |logb q (Reg n / (n*log q)^X.arithmeticRank n)|) := by
  have h := abelian hbg s
  rw [bsd_degree] at h
  exact of_results h

theorem abelian_finite_order {χ : ℝ} (s : BSDInputs q z γ χ T Q B Reg) (ht : AllRoots z) :
    PeriodicResults (abelianComplexity q b (bsdExponent χ f) T Y)
      (abelianError q (bsdExponent χ f) X B Reg) := by
  obtain ⟨_,hc⟩ := abelian_control s
  exact periodic_results hc ht

end Fluct.Standard
