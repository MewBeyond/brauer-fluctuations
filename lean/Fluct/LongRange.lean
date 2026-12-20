import Fluct.BGH
import Fluct.DivisorMoment

open Real Finset
open scoped Classical

noncomputable section
namespace Fluct

def cut (C : ℝ) : ℕ := ⌈C^16⌉₊

variable {b q n : ℕ} {z : Fin b → AC} {C : ℝ}

lemma cut_bounds (hC : 1 ≤ C) : C^16 ≤ (cut C:ℝ) ∧ (cut C:ℝ) ≤ 2 * C^16 := by
  have hc : 0 < C := by linarith
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans
    (by linarith [one_le_pow₀ hC (n := 16)])⟩

lemma cut_pos (hC : 1 ≤ C) : 0 < cut C := by
  have : 0 < C := by linarith
  exact Nat.ceil_pos.mpr (pow_pos this _)

lemma long_total (hbg : BiluGunHong) (hw : Weil q z) (hn : 0 < n) :
    total z n / log q ≤ b + b * (10^14 * (b:ℝ)^5 * (logStar n * tau n ^ 2)) := by
  have hp := log_q_pos hw.1
  have he : log 2 ≤ log q := log_le_log (by norm_num) (by exact_mod_cast hw.1)
  let t := fun i => if TorsionRoot (incl (z i)) then single (incl (z i)) n else 0
  let A := 10^14 * (b:ℝ)^5 * (logStar n * tau n ^ 2)
  have hA : 0 ≤ A := by
    have := logStar_pos n
    unfold A
    positivity
  have hi (i : Fin b) : single (incl (z i)) n / log q ≤ t i / log q + A := by
    unfold t
    split
    · exact le_add_of_nonneg_right hA
    · rename_i hx
      rw [zero_div, zero_add]
      exact log_cancellation hbg hw i hx hn
  rw [total, sum_div]
  apply le_trans (sum_le_sum fun i _ => hi i)
  rw [sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact add_le_add ((div_le_iff₀ hp).mpr
    ((torsion_sum hw n).trans (mul_le_mul_of_nonneg_left he (by positivity)))) le_rfl

theorem long_bound (hbg : BiluGunHong) (hw : Weil q z) (hC : 1 ≤ C) (hb : (b:ℝ) ≤ C)
    (hn : 0 < n) :
    total z n / (C * log q) ≤ (10^14+1) * C^5 * (logStar n * tau n ^ 2) := by
  have hc : 0 < C := by linarith
  have hv : 1 ≤ logStar n * tau n ^ 2 := one_le_mul_of_one_le_of_one_le
    (le_max_left _ _) (one_le_pow₀ (tau_ge hn))
  have ht : (0:ℝ) ≤ 10^14 := by norm_num
  have hτ := logStar_pos n
  rw [div_mul_eq_div_div_swap, div_le_iff₀ hc]
  apply (long_total hbg hw hn).trans
  have hr : (b:ℝ) ≤ C * (C^5 * (logStar n * tau n ^ 2)) :=
    hb.trans (le_mul_of_one_le_right hc.le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) hv))
  apply le_trans (add_le_add hr (mul_le_mul hb (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 5) ht) (by positivity))
      (by positivity) hc.le))
  exact le_of_eq (by ring)

def amplitude : ℝ := 32 * (10^14+1)
def momentCost : ℝ := amplitude^2 * 17^16

lemma momentCost_pos : 0 < momentCost := by unfold momentCost amplitude; positivity

lemma square_power (x : ℝ) (hn : 0 < n) :
    (x * ((n:ℝ)^(1/32:ℝ) * tau n^2) / n)^2 =
      x^2 * (1/(n:ℝ)^(7/8:ℝ)) * momentTerm (1/16) 4 n := by
  have hp : 0 < (n:ℝ) := by positivity
  have he : ((n:ℝ)^(1/32:ℝ))^2 / (n:ℝ)^2 =
      (1/(n:ℝ)^(7/8:ℝ)) * (1/(n:ℝ)^(1+(1:ℝ)/16)) := by
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast (n:ℝ) 2,← Real.rpow_sub hp,
      div_mul_div_comm,← Real.rpow_add hp,one_mul,
      one_div ((n:ℝ)^((7:ℝ)/8 + (1+1/16))),← Real.rpow_neg hp.le]
    norm_num
  rw [div_pow,mul_pow,mul_pow,← pow_mul]
  unfold momentTerm
  calc
    _ = x^2 * (((n:ℝ)^(1/32:ℝ))^2 / (n:ℝ)^2) * tau n^4 := by ring
    _ = _ := by rw [he]; ring

theorem analytic_tail {m : ℕ} (hbg : BiluGunHong) (hw : Weil q z)
    (hC : 1 ≤ C) (hb : (b:ℝ) ≤ C) (hm : 0 < m)
    (S : Finset ℕ) (hS : ∀ n ∈ S, m < n) :
    ∑ n ∈ S, (total z n / (C * log q) / n)^2 ≤ momentCost * C^10 / (m:ℝ)^(7/8:ℝ) := by
  have hp := log_q_pos hw.1
  have hc := one_pos.trans_le hC
  have ha : 0 < amplitude := by unfold amplitude; positivity
  have h (n : ℕ) (hmem : n ∈ S) :
      (total z n / (C * log q) / n)^2 ≤
      ((amplitude*C^5)^2 * (1/(m:ℝ)^(7/8:ℝ))) * momentTerm (1/16) 4 n := by
    have hn := hm.trans (hS _ hmem)
    have ht := total_nonneg z n
    have hx := (long_bound hbg hw hC hb hn).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (logStar_bound hn) (sq_nonneg _)) (by positivity))
    have hu := pow_le_pow_left₀ (div_nonneg (div_nonneg ht (by positivity)) (by positivity))
      (div_le_div_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) n)) 2
    apply hu.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
        (Real.rpow_le_rpow (by positivity : 0 ≤ (m:ℝ)) (Nat.cast_le.mpr (hS n hmem).le)
          (by norm_num : (0:ℝ) ≤ 7/8))) (sq_nonneg _)) (momentTerm_nn ..))
    rw [← square_power _ hn]
    unfold amplitude
    exact le_of_eq (by ring)
  apply (sum_le_sum h).trans
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (moment_series
    (show (0:ℝ) < 1/16 by norm_num) S 4) (by positivity))
  unfold momentCost
  exact le_of_eq (by ring)

end Fluct
