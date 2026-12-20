import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open Finset Real

noncomputable section
namespace Fluct

def loss (x : ℝ) : ℝ := max 0 (-log x)

lemma loss_nonneg (x : ℝ) : 0 ≤ loss x := le_max_left _ _

lemma loss_zero : loss 0 = 0 := by simp [loss]

lemma loss_anti {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : loss y ≤ loss x :=
  max_le_max le_rfl (neg_le_neg (log_le_log hx h))

lemma neg_log_le_loss (x : ℝ) : -log x ≤ loss x := le_max_right _ _

lemma loss_shift {x y A : ℝ} (h : -log x ≤ -log y + A) (ha : 0 ≤ A) :
    loss x ≤ loss y + A :=
  max_le (add_nonneg (loss_nonneg _) ha) (h.trans (add_le_add_right (neg_log_le_loss y) _))

lemma loss_le_of_log {x T : ℝ} (h : log x ≤ T) (ht : 0 ≤ T) :
    loss x ≤ T - log x := by
  exact max_le (sub_nonneg.mpr h) (by linarith)

lemma log_two_lower : 1 / 2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

lemma log_two_upper : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)]

lemma log_q_lower {q : ℕ} (hq : 2 ≤ q) : 1/2 ≤ log q :=
  log_two_lower.trans (log_le_log (by norm_num) (by exact_mod_cast hq))

lemma log_q_pos {q : ℕ} (hq : 2 ≤ q) : 0 < log q := by linarith [log_q_lower hq]

lemma sum_const_fin {b : ℕ} {f : Fin b → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) :
    ∑ i, f i ≤ b * c := by
  simpa using sum_le_card_nsmul univ f c (fun i _ => h i)

lemma joint_loss {b : ℕ} (x : Fin b → ℝ) {A T : ℝ}
    (hT : 0 ≤ T) (hx : ∀ i, log (x i) ≤ T)
    (hp : 0 ≤ ∑ i, (A + log (x i))) :
    ∑ i, loss (x i) ≤ b * (A + T) := by
  have h := sum_const_fin (b := b) (f := fun i => loss (x i) + (A + log (x i)))
    (c := A + T) (fun i => by linarith [loss_le_of_log (hx i) hT])
  rw [sum_add_distrib] at h
  linarith

end Fluct
