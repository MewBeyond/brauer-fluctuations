import Fluct.Series
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset Real

noncomputable section
namespace Fluct

lemma zetaTwo_bound : zetaTwo ≤ 17/10 := by
  rw [← zetaTwo_sum.tsum_eq]
  apply zetaTwo_sum.summable.tsum_le_of_sum_le
  intro S
  rw [← sum_filter_add_sum_filter_not S (fun n => n ≤ 3)]
  have h : S.filter (fun n => n ≤ 3) ⊆ range 4 :=
    fun _ hn => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hn).2)
  apply le_trans (add_le_add (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity))
    (one_tail (by decide : 0 < 3) _ (fun _ hn => lt_of_not_ge (mem_filter.mp hn).2)))
  norm_num [sum_range_succ]

lemma exp_bound (n : ℕ) : exp (n:ℝ) ≤ (2.72:ℝ)^n := by
  have he : exp 1 ≤ 2.72 := le_trans exp_one_lt_d9.le (by norm_num)
  rw [← mul_one (n:ℝ), exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le he _

lemma gal_constant : Gal.cost true ≤ 2000000000 := by
  have hu : exp 4 ≤ 2.72^4 := by simpa using exp_bound 4
  have hv : exp 18 ≤ 2.72^18 := by simpa using exp_bound 18
  have hw : exp 1 ≤ 2.72 := le_trans exp_one_lt_d9.le (by norm_num)
  have ht : √(exp 4 * 2) ≤ 10.5 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,by linarith⟩
  change exp 1 * (√(exp 4 * 2) * exp 18) ≤ _
  apply le_trans (mul_le_mul hw (mul_le_mul ht hv (by positivity) (by norm_num))
    (by positivity) (by norm_num))
  norm_num

theorem global_constant : globalConstant ≤ 10^11 := by
  have ht := mul_le_mul zetaTwo_bound gal_constant (Gal.cost_pos true).le (by norm_num)
  unfold globalConstant shortConstant
  linarith [zetaTwo_bound]

end Fluct
