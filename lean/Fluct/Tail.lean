import Fluct.Normalized
import Fluct.Cutoff

open Finset Real

noncomputable section
namespace Fluct

variable {b q m : ℕ} {z : Fin b → AC} {C : ℝ} {E : ℕ → ℝ} {D S : Finset ℕ}

def tailConstant : ℝ := 10^52

lemma tailConstant_pos : 0 < tailConstant := by unfold tailConstant; positivity

theorem tail_uniform (hbg : BiluGunHong) (hc : Control q z C D E)
    (hm : 0 < m) (hS : ∀ n ∈ S, m < n) :
    ∑ n ∈ S, scaled C E n ^ 2 ≤ tailConstant * C^10 / (m:ℝ)^(7/8:ℝ) := by
  let x := C^10/(m:ℝ)^(7/8:ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hu : (m:ℝ)^(7/8:ℝ) ≤ m :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm : (1:ℝ) ≤ m)
      (by norm_num : (7:ℝ)/8 ≤ 1)).trans (Real.rpow_one _).le
  have ha : ∑ n ∈ S, (1/(n:ℝ))^2 ≤ x := by
    simp only [div_pow, one_pow]
    exact (one_tail hm S hS).trans (div_le_div₀ (by positivity) (one_le_pow₀ hc.one)
      (by positivity) hu)
  have ht : ∑ n ∈ S, (total z n / (C * log q) / n)^2 ≤ momentCost * x := by
    rw [show momentCost * x = _ from (mul_div_assoc momentCost (C^10)
      ((m:ℝ)^(7/8:ℝ))).symm]
    exact analytic_tail hbg hc.weil hc.one hc.degree hm S hS
  have hd : ∑ n ∈ S, divSum D ordinary n ^ 2 ≤ 4*x := by
    apply (hc.budget.tail hm S hS).trans
    unfold x
    rw [← mul_div_assoc]
    apply div_le_div₀ (by positivity) _ (by positivity) hu
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hc.degree 4).trans
        (pow_le_pow_right₀ hc.one (by norm_num))) (by norm_num)
  apply (square_sum S (scaled C E) (fun n => 4 * (1/(n:ℝ)))
    (fun n => total z n / (C * log q) / n) (fun n => 8*divSum D ordinary n)
    (fun n _ => hc.scaled_nonneg n) (fun _ hn => hc.normalize (hm.trans (hS _ hn)))
    (scale_squares 4 S _ ha) ht (scale_squares 8 S _ hd)).trans
  rw [mul_div_assoc]
  change _ ≤ tailConstant * x
  unfold tailConstant momentCost amplitude
  linarith

theorem tail_square (hbg : BiluGunHong) (hc : Control q z C D E)
    (hS : ∀ n ∈ S, cut C < n) :
    ∑ n ∈ S, scaled C E n ^ 2 ≤ tailConstant / C^4 := by
  have hp := hc.pos
  have hm := cut_pos hc.one
  apply (tail_uniform hbg hc hm hS).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (cut_decay hc.one) tailConstant_pos.le

theorem tail_wide (hbg : BiluGunHong) (hc : Control q z C D E)
    (hS : ∀ n ∈ S, wide C < n) :
    ∑ n ∈ S, scaled C E n ^ 2 ≤ 1 := by
  have hp := hc.pos
  have hm := wide_pos hc.one
  apply (tail_uniform hbg hc hm hS).trans
  rw [div_le_iff₀ (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc.one (by norm_num : 10 ≤ 14))
    tailConstant_pos.le).trans (wide_decay hc.one)

end Fluct
