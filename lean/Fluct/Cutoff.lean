import Fluct.LongRange
import Fluct.Short

open Real Finset

noncomputable section
namespace Fluct

variable {C : ℝ}

lemma log_sqrt (hc : 1 ≤ C) : log C ≤ 2 * √C := by
  have h := log_le_rpow_div (zero_le_one.trans hc) (by norm_num : (0:ℝ) < 1/2)
  rw [← Real.sqrt_eq_rpow] at h
  linarith

def wide (C : ℝ) : ℕ := 2^200 * cut C

lemma wide_pos (hc : 1 ≤ C) : 0 < wide C := Nat.mul_pos (by norm_num) (cut_pos hc)

lemma cutoff_estimate (hc : 1 ≤ C) : cutoffLog (wide C) ≤ 940 * √C := by
  have hp := wide_pos hc
  have hv := one_pos.trans_le hc
  have hu : 4 * (wide C:ℝ) ≤ 2^203 * C^16 := by
    unfold wide
    push_cast
    linarith [(cut_bounds hc).2]
  have ht := log_le_log (by positivity : (0:ℝ) < 4 * (wide C:ℝ)) hu
  rw [Real.log_mul (by positivity : (2:ℝ)^203 ≠ 0) (by positivity), log_pow, log_pow] at ht
  unfold cutoffLog
  push_cast at ht
  linarith [log_two_upper, log_sqrt hc, Real.one_le_sqrt.mpr hc]

lemma cut_decay (hC : 1 ≤ C) : C^14 ≤ (cut C:ℝ)^(7/8:ℝ) := by
  have hv := one_pos.trans_le hC
  apply le_trans _ (Real.rpow_le_rpow (by positivity) (cut_bounds hC).1 (by norm_num : (0:ℝ) ≤ 7/8))
  rw [← Real.rpow_natCast_mul hv.le,← Real.rpow_natCast C 14]
  norm_num

lemma wide_decay (hC : 1 ≤ C) :
    10^52 * C^14 ≤ (wide C:ℝ)^(7/8:ℝ) := by
  unfold wide
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul
    (by norm_num : (0:ℝ) ≤ 2)]
  apply mul_le_mul _ (cut_decay hC) (by positivity) (by positivity)
  rw [show ((200:ℕ):ℝ) * (7 / 8) = ((175:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  norm_num

lemma short_point {b q n : ℕ} {z : Fin b → AC} {H : Finset ℕ} (hw : Weil q z)
    (hc : 1 ≤ C) (hb : (b:ℝ) ≤ C)
    (hs : total z n ≤ b*cutoffLog (wide C) + 3*b*log q*mass H primitive n) :
    4*(1/(n:ℝ)) + total z n / (C * log q) / n ≤
      1884*√C*(1/(n:ℝ)) + 3*divSum H primitive n := by
  have hp := log_q_pos hw.1
  have hv := one_pos.trans_le hc
  have hj := cutoffLog_nonneg (wide_pos hc)
  have hm := mass_primitive_nn H n
  have he : total z n / (C * log q) ≤ 2 * cutoffLog (wide C) + 3 * mass H primitive n := by
    rw [div_le_iff₀ (by positivity)]
    apply hs.trans
    have hd : (b:ℝ) ≤ 2*C*log q := by
      linarith [mul_le_mul_of_nonneg_left (log_q_lower hw.1) hv.le]
    linarith [mul_le_mul_of_nonneg_right hd hj,
      mul_le_mul_of_nonneg_right hb (mul_nonneg hp.le hm)]
  unfold divSum
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith [cutoff_estimate hc, Real.one_le_sqrt.mpr hc])
    (Nat.cast_nonneg _)

end Fluct
