import Mathlib.Analysis.PSeries
import Fluct.Loss

open Real Finset

noncomputable section
namespace Fluct

lemma one_step_power {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    1 / ((u+1)^(1+t)) ≤ (1 / u^t - 1 / (u+1)^t) / t := by
  have hp : 0 < (u+1)/u := by positivity
  have he : 1/(u+1) ≤ log ((u+1)/u) := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv, inv_div] at h
    have hi : u/(u+1) - 1 = -(1/(u+1)) := by field_simp; ring
    linarith
  have hk := log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp t)
  rw [log_rpow hp, Real.div_rpow (by positivity) hu.le] at hk
  have hv := (mul_le_mul_of_nonneg_left he ht.le).trans hk
  rw [Real.rpow_add (by positivity), Real.rpow_one, le_div_iff₀ ht]
  field_simp at hv ⊢
  linarith

lemma total_power_range {t : ℝ} (ht : 0 < t) {m n : ℕ} (hm : 0 < m) (h : m ≤ n) :
    ∑ i ∈ Ico m n, 1 / (((i:ℝ)+1)^(1+t)) ≤ 1 / (m:ℝ)^t / t := by
  let f := fun i : ℕ => -(1 / (i:ℝ)^t / t)
  have he (i : ℕ) (hi : i ∈ Ico m n) :
      1 / (((i:ℝ)+1)^(1+t)) ≤ f (i+1) - f i := by
    have hb := hm.trans_le (mem_Ico.mp hi).1
    apply (one_step_power (by exact_mod_cast hb : 0 < (i:ℝ)) ht).trans
    unfold f
    push_cast
    exact le_of_eq (by ring)
  apply (sum_le_sum he).trans
  rw [sum_Ico_sub f h]
  unfold f
  have hp : 0 ≤ 1 / (n:ℝ)^t / t := by positivity
  linarith

theorem power_tail {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : 0 < m)
    (S : Finset ℕ) (hS : ∀ n ∈ S, m < n) :
    ∑ n ∈ S, 1 / ((n:ℝ)^(1+t)) ≤ 1 / (m:ℝ)^t / t := by
  let T := S.image Nat.pred
  let N := max m (S.sup id)
  have hi : Set.InjOn Nat.pred S := by
    intro i h1 j h2 he
    have := hS _ h1
    have := hS _ h2
    simp only [Nat.pred_eq_sub_one] at he
    omega
  have hh : T ⊆ Ico m N := by
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    have hv : n ≤ N := (le_sup (f := id) hn).trans (le_max_right _ _)
    have := hS _ hn
    rw [Nat.pred_eq_sub_one]
    exact mem_Ico.mpr (by omega)
  apply le_trans _ (total_power_range ht hm (le_max_left m (S.sup id)))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => by positivity))
  unfold T
  rw [sum_image hi]
  apply sum_le_sum
  intro n hn
  have hp : (n.pred:ℝ)+1 = n := by
    exact_mod_cast Nat.succ_pred_eq_of_pos (hm.trans (hS n hn))
  rw [hp]

lemma power_series_bound {t : ℝ} (ht : 0 < t) :
    ∑' n : ℕ, 1 / ((n:ℝ)^(1+t)) ≤ 1 + 1/t := by
  have hs : 1 < 1+t := by linarith
  apply (Real.summable_one_div_nat_rpow.mpr hs).tsum_le_of_sum_le
  intro S
  rw [← sum_filter_add_sum_filter_not S (fun i => i ≤ 1)]
  apply add_le_add
  · apply le_trans (sum_le_sum_of_subset_of_nonneg
      (t := range 2) (fun i hi => mem_range.mpr (by have := (mem_filter.mp hi).2; omega))
      (fun _ _ _ => by positivity))
    simp [sum_range_succ, Real.zero_rpow (by linarith : (1:ℝ)+t ≠ 0)]
  · simpa only [Nat.cast_one, Real.one_rpow, div_one] using
      power_tail ht Nat.one_pos (S.filter (fun n => ¬ n ≤ 1))
        (fun _ h => lt_of_not_ge (mem_filter.mp h).2)

end Fluct
