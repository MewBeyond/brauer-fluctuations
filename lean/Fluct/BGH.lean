import Fluct.Height
import Fluct.Divisors
import Fluct.Unity

open Real Finset Polynomial
open scoped Classical

noncomputable section
namespace Fluct

/-- Bilu–Gun–Hong, Proposition 8.1(2), restricted to unit-modulus conjugates. -/
def BiluGunHong : Prop :=
  ∀ x : AC, x ≠ 0 → ¬TorsionRoot (incl x) → (∀ σ : AC ≃ₐ[ℚ] AC, ‖incl (σ x)‖ = 1) →
  ∀ s : ℕ, 0 < s →
  -(10^14 * (degQ x : ℝ)^5 * unitHeight x * 2^s.primeFactors.card * logStar s)
    ≤ log ‖cy s (incl x)‖

variable {b q n : ℕ} {z : Fin b → AC}

lemma split_log {x : ℂ} (hx : ¬TorsionRoot x) (hn : 0 < n) :
    log ‖1 - x^n‖ = ∑ s ∈ n.divisors, log ‖cy s x‖ := by
  have he : x^n - 1 = ∏ s ∈ n.divisors, cy s x := by
    simp only [cy, ← eval_prod, prod_cyclotomic_eq_X_pow_sub_one hn, eval_sub, eval_pow,
      eval_X, eval_one]
  rw [norm_sub_rev, he, norm_prod]
  apply Real.log_prod
  intro s hs
  have h := Nat.pos_of_mem_divisors hs
  exact norm_ne_zero_iff.mpr (cy_ne_of_pow h (fun e => hx ⟨s,h,e⟩))

lemma logStar_pos (n : ℕ) : 0 < logStar n := lt_of_lt_of_le one_pos (le_max_left _ _)

lemma one_cyclotomic (hbg : BiluGunHong) (hw : Weil q z) (i : Fin b)
    (hx : ¬TorsionRoot (incl (z i))) {s : ℕ} (hs : s ∈ n.divisors) :
    -log ‖cy s (incl (z i))‖ ≤ 10^14 * (b:ℝ)^5 * log q * tau n * logStar n := by
  have hp := Nat.pos_of_mem_divisors hs
  have hq := log_q_pos hw.1
  have he : z i ≠ 0 := by
    intro he
    have hz := hw.2.1 i
    simp [he] at hz
  have ht := hbg _ he hx (hw.conjugates i) s hp
  have hl : logStar s ≤ logStar n := max_le_max le_rfl
    (log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hs).2) (Nat.dvd_of_mem_divisors hs))))
  have hd : (degQ (z i):ℝ) ≤ b := by exact_mod_cast hw.degree i
  have hv := height_bound (show 0 < q by have := hw.1; omega) (hw.integral i)
  apply le_trans (neg_le_neg ht)
  rw [neg_neg]
  have hτ := tau_pos (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hs).2)
  apply mul_le_mul _ hl (logStar_pos s).le (by positivity)
  apply mul_le_mul _ (omega_le hs) (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 5) (by norm_num)) hq.le)

theorem log_cancellation (hbg : BiluGunHong) (hw : Weil q z) (i : Fin b)
    (hx : ¬TorsionRoot (incl (z i))) (hn : 0 < n) :
    single (incl (z i)) n / log q ≤ 10^14 * (b:ℝ)^5 * (logStar n * tau n ^ 2) := by
  have hl := logStar_pos n
  have hp := log_q_pos hw.1
  apply (div_le_iff₀ hp).mpr
  refine max_le (by positivity) ?_
  rw [split_log hx hn, ← sum_neg_distrib]
  apply le_trans (sum_le_sum fun s hs => one_cyclotomic hbg hw i hx hs)
  rw [sum_const, nsmul_eq_mul]
  unfold tau
  exact le_of_eq (by ring)

end Fluct
