import Fluct.Residues
import Fluct.Hits

open Real Finset

noncomputable section
namespace Fluct

variable {r : ℚ} {t : ℝ} {M n : ℕ}

lemma gap_comparison (he : (4:ℝ)*M*|(r.den:ℝ)*t - r.num| ≤ 1) (hu : n ≤ M) :
    (gap r t n : ℝ) ≤ r.den * |n*t - round (n*t)| + 1/4 := by
  have he' : (n:ℝ) * |(r.den:ℝ)*t - r.num| ≤ 1/4 := by
    linarith [mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ M by exact_mod_cast hu)
      (abs_nonneg ((r.den:ℝ)*t - r.num))]
  unfold gap signedGap
  rw [Nat.cast_natAbs, Int.cast_abs]
  push_cast
  calc
    _ = |(r.den:ℝ)*(n*t - round (n*t)) - (n:ℝ)*((r.den:ℝ)*t-r.num)| := by
      congr 1
      ring
    _ ≤ _ := (abs_sub _ _).trans (by
      rw [abs_mul, Nat.abs_cast, abs_mul (n:ℝ), Nat.abs_cast]
      exact add_le_add le_rfl he')

lemma gap_le_den (he : (4:ℝ)*M*|(r.den:ℝ)*t - r.num| ≤ 1) (hu : n ≤ M) :
    gap r t n ≤ r.den := by
  have hd : (1:ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have hb := mul_le_mul_of_nonneg_left (abs_sub_round (n*t)) (Nat.cast_nonneg (α := ℝ) r.den)
  have h : (gap r t n:ℝ) ≤ r.den := by linarith [gap_comparison he hu]
  exact_mod_cast h

lemma off_loss (he : (4:ℝ)*M*|(r.den:ℝ)*t - r.num| ≤ 1)
    (hu : n ≤ M) (hd : ¬ r.den ∣ n) :
    single (turn t) n ≤ log r.den - log (gap r t n) := by
  have hp : (1:ℝ) ≤ gap r t n := by exact_mod_cast gap_pos t hd
  have hn : 0 < (gap r t n:ℝ) := by linarith
  have hh : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have ha := chord_lower (abs_sub_round (n*t))
  rw [turn_sub_int, ← pow_turn] at ha
  have hl : (gap r t n:ℝ)/r.den ≤ ‖1 - (turn t)^n‖ := by
    rw [div_le_iff₀ hh]
    linarith [gap_comparison he hu, mul_le_mul_of_nonneg_left ha hh.le]
  have h := log_le_log (div_pos hn hh) hl
  rw [log_div hn.ne' hh.ne'] at h
  exact max_le (sub_nonneg.mpr (log_le_log hn (by exact_mod_cast gap_le_den he hu))) (by linarith)

theorem off_mean (he : (4:ℝ)*M*|(r.den:ℝ)*t - r.num| ≤ 1) (hr : r.den ≤ 4*M) :
    ∑ n ∈ Icc 1 M with ¬ r.den ∣ n, single (turn t) n ≤ 10 * M := by
  let S := {n ∈ Icc 1 M | ¬ r.den ∣ n}
  have hu (n) (hn : n ∈ S) : n ≤ M := (mem_Icc.mp (mem_filter.mp hn).1).2
  have hm (n) (hn : n ∈ S) : gap r t n ∈ Icc 1 r.den :=
    mem_Icc.mpr ⟨gap_pos t (mem_filter.mp hn).2, gap_le_den he (hu n hn)⟩
  let B : ℝ := ((M / r.den : ℕ) + 1 : ℝ) * 2
  calc
    _ ≤ ∑ n ∈ S, (log r.den - log (gap r t n)) :=
      sum_le_sum fun n hn => off_loss he (hu n hn) (mem_filter.mp hn).2
    _ ≤ B * ∑ d ∈ Icc 1 r.den, (log r.den - log (d:ℝ)) := by
      rw [← sum_fiberwise_of_maps_to' hm (fun d => log r.den - log (d:ℝ)), mul_sum]
      apply sum_le_sum
      intro d hd
      obtain ⟨hd,hle⟩ := mem_Icc.mp hd
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right
      · unfold B
        exact_mod_cast gap_count r t M hu d
      · exact sub_nonneg.mpr (log_le_log (by exact_mod_cast hd) (by exact_mod_cast hle))
    _ ≤ B * r.den := mul_le_mul_of_nonneg_left
      (by simpa using log_cost r.den r.den) (by unfold B; positivity)
    _ ≤ _ := by
      have hd : ((M / r.den : ℕ):ℝ) * r.den ≤ M := by exact_mod_cast Nat.div_mul_le_self M r.den
      have hr' : (r.den:ℝ) ≤ 4*M := by exact_mod_cast hr
      unfold B
      linarith

end Fluct
