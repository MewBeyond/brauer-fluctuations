import Fluct.SpecialValue

open Polynomial Real Finset
open scoped Classical

noncomputable section
namespace Fluct.Standard

variable {q b : ℕ} {β : Fin b → ℂ} {P : ℤ[X]} {z : Fin b → AC}

/-- Reciprocal roots with all their multiplicities. -/
def ComplexWeil (q : ℕ) (β : Fin b → ℂ) (P : ℤ[X]) : Prop :=
  2 ≤ q ∧ (∀ i, ‖β i‖ = q) ∧ P.Monic ∧ P.natDegree = b ∧
    P.map (algebraMap ℤ ℂ) = ∏ i, (X-C (β i))

theorem complex_lift (h : ComplexWeil q β P) :
    ∃ z : Fin b → AC, Weil q z ∧ ∀ i, incl (z i) = β i / q := by
  obtain ⟨hq,hv,hm,hd,he⟩ := h
  have hi (i : Fin b) : IsIntegral ℤ (β i) := by
    refine ⟨P,hm,?_⟩
    rw [← eval_map, he, eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  let w : Fin b → AC := fun i =>
    ⟨β i,mem_algebraicClosure_iff.mpr ((hi i).tower_top (A := ℚ)).isAlgebraic⟩
  let z : Fin b → AC := fun i => w i/q
  have hw (i : Fin b) : incl (z i) = β i / q := by
    rw [show z i = w i/q from rfl,map_div₀,map_natCast]
    rfl
  have hp : 0 < q := by omega
  refine ⟨z,⟨hq,fun i => ?_,P,hm,hd,?_⟩,hw⟩
  · rw [hw,norm_div,hv,Complex.norm_natCast,div_self (by positivity)]
  · apply Polynomial.map_injective incl incl.injective
    have hi' : incl.comp (algebraMap ℤ AC) = algebraMap ℤ ℂ := Subsingleton.elim _ _
    rw [Polynomial.map_map,hi',he,Polynomial.map_prod]
    apply prod_congr rfl
    intro i _
    rw [Polynomial.map_sub,map_X,Polynomial.map_C,map_mul,map_natCast,hw,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne' : (q:ℂ) ≠ 0)]

def logLoss (x : ℂ) := if x = 0 then 0 else max 0 (log (1/‖x‖))

lemma logLoss_eq (x : ℂ) : logLoss x = loss ‖x‖ := by
  by_cases h : x = 0
  · simp [logLoss,h,loss]
  · rw [logLoss, if_neg h,one_div,log_inv,loss]

theorem integer_bound (h : ComplexWeil q β P) (m : ℕ) :
    ∑ i, logLoss (1 - (β i / q)^m) ≤ b*m*log q + b*log 2 := by
  obtain ⟨z,hw,he⟩ := complex_lift h
  simpa only [total,single,he,logLoss_eq] using integer_evaluation hw m

def removed (z : Fin b → AC) (n : ℕ) :=
  ∏ i ∈ univ.filter (fun i => incl (z i)^n ≠ 1), ‖1 - incl (z i)^n‖

lemma omitted_product (z : Fin b → AC) (n : ℕ) :
    special z n = removed z n := by
  rw [special,removed,prod_filter]
  refine prod_congr rfl fun i _ => ?_
  by_cases hv : incl (z i)^n = 1
  · rw [hv]; simp [skipNorm]
  · rw [if_pos hv,skipNorm,if_neg (sub_ne_zero.mpr (Ne.symm hv))]

end Fluct.Standard
