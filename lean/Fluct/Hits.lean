import Fluct.Evaluate
import Fluct.Circle
import Fluct.Nearest

open Real Finset

noncomputable section
namespace Fluct

lemma turn_residual {r : ℚ} {n : ℕ} (hd : r.den ∣ n) (t : ℝ) :
    turn (n * (t-r)) = (turn t)^n := by
  rw [mul_sub, turn_sub, ← pow_turn, ← pow_turn]
  obtain ⟨m, rfl⟩ := hd
  rw [pow_mul (turn r), (turn_primitive r).pow_eq_one, one_pow, div_one]

lemma residual_le {r : ℚ} {n : ℕ} {t : ℝ} (hn : 0 < n) (hd : r.den ∣ n) :
    |(r.den:ℝ) * (t-r)| ≤ |(n:ℝ) * (t-r)| := by
  simp only [abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_dvd hn hd) (abs_nonneg _)

lemma multiple_loss {r : ℚ} {n : ℕ} {t : ℝ} (hn : 0 < n) (hd : r.den ∣ n)
    (ht : |(n:ℝ) * (t-r)| ≤ 1/2) : single (turn t) n ≤ single (turn t) r.den := by
  by_cases h : t = (r:ℝ)
  · have he := turn_residual hd t
    rw [h, sub_self, mul_zero] at he
    simp only [single, h, ← he, (turn_primitive r).pow_eq_one]
    simp [turn]
  have hb := residual_le (t := t) hn hd
  have hh := chord_mono hb ht
  have h0 := chord_lower (hb.trans ht)
  have hp : 0 < |(r.den:ℝ) * (t-r)| :=
    abs_pos.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr r.den_nz) (sub_ne_zero.mpr h))
  rw [turn_residual hd, turn_residual (dvd_refl r.den)] at hh
  rw [turn_residual (dvd_refl r.den)] at h0
  exact loss_anti (by linarith) hh

lemma dirichlet_multiple {M n : ℕ} {t : ℝ} {r : ℚ}
    (he : (4:ℝ)*M*|(r.den:ℝ)*t - r.num| ≤ 1)
    (hn : 0 < n) (hu : n ≤ M) (hd : r.den ∣ n) :
    single (turn t) n ≤ single (turn t) r.den := by
  apply multiple_loss hn hd
  rw [abs_mul, Nat.abs_cast]
  rw [den_error] at he
  have hm : (n:ℝ) ≤ M * (r.den : ℝ) := by
    exact_mod_cast hu.trans (Nat.le_mul_of_pos_right _ r.den_pos)
  linarith [mul_le_mul_of_nonneg_right hm (abs_nonneg (t-(r:ℝ)))]

def cutoffLog (Y : ℕ) : ℝ := 4 * log (4 * (Y:ℝ))

lemma cutoffLog_nonneg {Y : ℕ} (hY : 0 < Y) : 0 ≤ cutoffLog Y := by
  have h : (1:ℝ) ≤ Y := by exact_mod_cast hY
  exact mul_nonneg (by norm_num) (log_nonneg (by linarith))

lemma small_chord {Y : ℕ} (hY : 0 < Y) {u : ℝ} (hu : 0 ≤ u)
    (hh : cutoffLog Y < loss u) : (Y:ℝ)^2 * u < 1 := by
  have h : -log u > cutoffLog Y := (lt_max_iff.mp hh).resolve_left
    (not_lt.mpr (cutoffLog_nonneg hY))
  have h0 : 0 < u := hu.lt_of_ne (fun he => by
    rw [← he, log_zero, neg_zero] at h
    exact (not_lt.mpr (cutoffLog_nonneg hY)) h)
  have hy : 1 ≤ (Y:ℝ) := by exact_mod_cast hY
  apply (log_lt_log_iff (by positivity) (by norm_num)).mp
  rw [log_mul (by positivity) h0.ne', log_pow, log_one]
  unfold cutoffLog at h
  norm_num
  linarith [log_nonneg hy, log_le_log (by positivity : 0 < (Y:ℝ))
    (show (Y:ℝ) ≤ 4 * (Y:ℝ) by linarith)]

lemma hit_close {Y n : ℕ} {t : ℝ} (hY : 0 < Y) (hn : 0 < n)
    (hh : cutoffLog Y < single (turn t) n) :
    (Y:ℝ)^2 * |t - closeRat t n| < 1/4 := by
  have hs := small_chord hY (norm_nonneg _) hh
  have hc := chord_lower (abs_sub_round (n*t))
  rw [turn_sub_int, ← pow_turn, closeRat_error t hn] at hc
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 4 * |t - closeRat t n| ≤ ‖1 - (turn t)^n‖ :=
    le_trans (by nlinarith [abs_nonneg (t - closeRat t n)]) hc
  linarith [mul_le_mul_of_nonneg_left hr (sq_nonneg (Y:ℝ))]

theorem denominator_unique {Y n m : ℕ} {t : ℝ} (hY : 0 < Y)
    (hn : n ∈ Icc 1 Y) (hm : m ∈ Icc 1 Y)
    (en : cutoffLog Y < single (turn t) n) (em : cutoffLog Y < single (turn t) m) :
    closeRat t n = closeRat t m := by
  obtain ⟨hn,hu⟩ := mem_Icc.mp hn
  obtain ⟨hm,hv⟩ := mem_Icc.mp hm
  exact rat_unique ((Nat.le_of_dvd hn (closeRat_dvd t n)).trans hu)
    ((Nat.le_of_dvd hm (closeRat_dvd t m)).trans hv) t
    (hit_close hY hn en) (hit_close hY hm em)

end Fluct
