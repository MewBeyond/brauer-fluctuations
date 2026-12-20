import Fluct.Cyclotomic

open Polynomial Real Finset

noncomputable section
namespace Fluct

def degQ (x : AC) := (minpoly ℚ x).natDegree

def leadingSet (x : AC) : Set ℕ :=
  {m | 0 < m ∧ ∃ P : ℤ[X], P.natDegree = degQ x ∧ P.leadingCoeff = m ∧ aeval x P = 0}

/-- Logarithmic height in the case where all conjugates have modulus one. -/
def unitHeight (x : AC) := log ((sInf (leadingSet x) : ℕ)) / degQ x

lemma degQ_pos (x : AC) : 0 < degQ x :=
  minpoly.natDegree_pos (IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x))

lemma degree_test (x : AC) (P : ℚ[X]) (hd : 0 < P.natDegree) (he : aeval x P = 0) :
    degQ x ≤ P.natDegree :=
  natDegree_le_of_dvd (minpoly.dvd ℚ _ he) (by intro hp; simp [hp] at hd)

lemma scale_degree_le (x : AC) {r : ℚ} (hr : r ≠ 0) :
    degQ x ≤ degQ (algebraMap ℚ AC r * x) := by
  let y := algebraMap ℚ AC r * x
  let P := (minpoly ℚ y).comp (C r * X)
  have hd : P.natDegree = degQ y := by
    unfold P
    rw [natDegree_comp, natDegree_C_mul_X r hr, mul_one]
    rfl
  rw [← show degQ y = degQ (algebraMap ℚ AC r * x) from rfl, ← hd]
  apply degree_test _ _ (hd.symm ▸ degQ_pos y)
  unfold P
  rw [aeval_comp, map_mul, aeval_C, aeval_X]
  exact minpoly.aeval _ _

lemma degree_scale (x : AC) {q : ℕ} (hq : 0 < q) : degQ (q*x) = degQ x := by
  have h : (q:ℚ) ≠ 0 := by positivity
  apply le_antisymm
  · have he := scale_degree_le (q*x) (inv_ne_zero h)
    simpa [inv_mul_cancel_left₀ (show (q:AC) ≠ 0 from Nat.cast_ne_zero.mpr hq.ne')] using he
  · simpa using scale_degree_le x h

lemma scale_leading {x : AC} {q : ℕ} (hq : 0 < q) (hi : IsIntegral ℤ (q*x)) :
    q ^ degQ x ∈ leadingSet x := by
  have hd : (minpoly ℤ (q*x)).natDegree = degQ x := by
    have he := degree_scale x hq
    unfold degQ at he
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,
      (minpoly.monic hi).natDegree_map] at he
    exact he
  have hm := natDegree_C_mul_X (q:ℤ) (by positivity)
  refine ⟨pow_pos hq _, (minpoly ℤ (q*x)).comp (C (q:ℤ)*X), ?_, ?_, ?_⟩
  · rw [natDegree_comp, hm, hd, mul_one]
  · rw [leadingCoeff_comp (by omega : (C (q:ℤ)*X).natDegree ≠ 0), leadingCoeff_C_mul_X,
      (minpoly.monic hi).leadingCoeff, hd, one_mul, Nat.cast_pow]
  · rw [aeval_comp, map_mul, aeval_C, map_natCast, aeval_X]
    exact minpoly.aeval _ _

lemma height_bound {x : AC} {q : ℕ} (hq : 0 < q) (hi : IsIntegral ℤ (q*x)) :
    unitHeight x ≤ log q := by
  have hm := scale_leading hq hi
  have hp : 0 < (sInf (leadingSet x) : ℕ) := (Nat.sInf_mem ⟨_,hm⟩).1
  have he := log_le_log (by exact_mod_cast hp : 0 < ((sInf (leadingSet x) : ℕ):ℝ))
    (Nat.cast_le.mpr (Nat.sInf_le hm))
  rw [Nat.cast_pow, log_pow, mul_comm] at he
  exact (div_le_iff₀ (by exact_mod_cast degQ_pos x : 0 < (degQ x : ℝ))).mpr he

variable {b q : ℕ} {z : Fin b → AC}

lemma Weil.degree (hw : Weil q z) (i : Fin b) : degQ (z i) ≤ b := by
  obtain ⟨P,hp,hd,he⟩ := hw.2.2
  rw [← degree_scale (z i) (show 0 < q by have := hw.1; omega)]
  have hr : (q*z i) ∈ (P.map (algebraMap ℤ AC)).roots := by
    rw [prod_of_factors (β := fun i => q*z i) he]
    exact Multiset.mem_map.mpr ⟨i,mem_univ_val i,rfl⟩
  have hb : (P.map (algebraMap ℤ ℚ)).natDegree = b := (hp.natDegree_map _).trans hd
  apply le_trans _ hb.le
  apply degree_test _ _ (by rw [hb]; exact Fin.pos i)
  rw [aeval_map_algebraMap, aeval_def, ← eval_map]
  exact (mem_roots (hp.map _).ne_zero).mp hr

lemma Weil.conjugates (hw : Weil q z) (i : Fin b) (σ : AC ≃ₐ[ℚ] AC) :
    ‖incl (σ (z i))‖ = 1 := by
  have h : σ (z i) ∈ univ.val.map z := by
    rw [← hw.stable σ]
    exact Multiset.mem_map.mpr ⟨i,mem_univ_val i,rfl⟩
  obtain ⟨j,_,e⟩ := Multiset.mem_map.mp h
  exact e ▸ hw.2.1 j

end Fluct
