import Fluct.Evaluate
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex

open Real Finset Polynomial

noncomputable section
namespace Fluct

def cy {K : Type*} [Field K] (h : ℕ) (x : K) := eval x (cyclotomic h K)

lemma map_cy {R S : Type*} [Field R] [Field S] (f : R →+* S) (h : ℕ) (x : R) :
    f (cy h x) = cy h (f x) := by
  unfold cy
  rw [← eval₂_at_apply, ← eval_map, map_cyclotomic]

lemma cy_eq_prod {K : Type*} [Field K] {h : ℕ} {ξ : K} (hp : IsPrimitiveRoot ξ h)
    (x : K) : cy h x = ∏ v ∈ primitiveRoots h K, (x - v) := by
  unfold cy
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hp, eval_prod]
  simp

lemma int_cy {q h : ℕ} (hh : 0 < h) {x : AC} (hi : IsIntegral ℤ (q * x)) :
    IsIntegral ℤ ((q : AC)^h.totient * cy h x) := by
  haveI : NeZero h := ⟨hh.ne'⟩
  haveI : NeZero (h : AC) := ⟨Nat.cast_ne_zero.mpr hh.ne'⟩
  haveI : IsAlgClosed AC := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨ξ,hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot AC h
  rw [cy_eq_prod hξ, ← hξ.card_primitiveRoots, ← prod_const, ← Finset.prod_mul_distrib]
  apply IsIntegral.prod
  intro v hv
  have hv' := (mem_primitiveRoots hh).mp hv
  have hint : IsIntegral ℤ v :=
    IsIntegral.of_pow hh (by rw [hv'.pow_eq_one]; exact isIntegral_one)
  rw [mul_sub]
  exact hi.sub ((int_nat q).mul hint)

lemma norm_cy_le {x : ℂ} (hx : ‖x‖ = 1) {h : ℕ} (hh : 0 < h) :
    ‖cy h x‖ ≤ 2 ^ h.totient := by
  have hp := Complex.isPrimitiveRoot_exp h hh.ne'
  rw [cy_eq_prod hp, norm_prod, ← hp.card_primitiveRoots, ← prod_const]
  apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro v hv
  exact (norm_sub_le _ _).trans (by rw [hx, ((mem_primitiveRoots hh).mp hv).norm'_eq_one hh.ne']; norm_num)

lemma cy_ne_of_pow {x : ℂ} {h : ℕ} (hh : 0 < h) (hne : x^h ≠ 1) : cy h x ≠ 0 := by
  have hp := Complex.isPrimitiveRoot_exp h hh.ne'
  rw [cy_eq_prod hp, prod_ne_zero_iff]
  intro v hv he
  exact hne ((sub_eq_zero.mp he).symm ▸ ((mem_primitiveRoots hh).mp hv).pow_eq_one)

theorem primitive_evaluation {b q : ℕ} {z : Fin b → AC} (hw : Weil q z)
    {h : ℕ} (hh : 0 < h) :
    ∑ i, loss ‖cy h (incl (z i))‖ ≤ (b : ℝ) * (h.totient * (log q + log 2)) := by
  have h2 := log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  have e := joint_evaluation hw (cy h) h.totient (T := h.totient * log 2)
    (fun i => int_cy hh (hw.integral i))
    (fun σ x => map_cy σ.toRingEquiv.toRingHom h x) (by positivity) fun i => by
      rw [map_cy, ← log_pow]
      exact log_norm_upper (one_le_pow₀ (by norm_num)) (norm_cy_le (hw.2.1 i) hh)
  simp only [map_cy, ← mul_add] at e
  exact e

end Fluct
