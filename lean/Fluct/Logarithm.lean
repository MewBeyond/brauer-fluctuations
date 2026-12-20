import Fluct.Evaluate
import Mathlib.Algebra.BigOperators.Field

open Real Finset

noncomputable section
namespace Fluct

def logQ (q : ℕ) (x : ℝ) := log x / log q
def complexity (q b : ℕ) (a W : ℝ) := 2 + b + |a| + logQ q W
def error (q : ℕ) (a : ℝ) (B J : ℕ → ℝ) (n : ℕ) :=
  |logQ q (B n) - (n:ℝ) * a| + |logQ q (J n)|

variable {q b n : ℕ} {x y a W : ℝ}

lemma error_nn (q : ℕ) (a : ℝ) (B J : ℕ → ℝ) (n : ℕ) : 0 ≤ error q a B J n :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma logQ_nn (hq : 2 ≤ q) (hx : 1 ≤ x) : 0 ≤ logQ q x :=
  div_nonneg (log_nonneg hx) (log_q_pos hq).le

lemma logQ_mono (hq : 2 ≤ q) (hx : 0 < x) (he : x ≤ y) : logQ q x ≤ logQ q y :=
  div_le_div_of_nonneg_right (log_le_log hx he) (log_q_pos hq).le

lemma logQ_mul (q : ℕ) (hx : 0 < x) (hy : 0 < y) :
    logQ q (x*y) = logQ q x + logQ q y := by
  rw [logQ, Real.log_mul hx.ne' hy.ne', add_div]
  rfl

lemma logQ_div (q : ℕ) (hx : 0 < x) (hy : 0 < y) :
    logQ q (x/y) = logQ q x - logQ q y := by
  rw [logQ, Real.log_div hx.ne' hy.ne', sub_div]
  rfl

lemma logQ_power (q : ℕ) (x : ℝ) (m : ℕ) :
    logQ q (x^m) = (m:ℝ) * logQ q x := by rw [logQ, Real.log_pow, mul_div_assoc]; rfl

lemma qpos (hq : 2 ≤ q) : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)

lemma logQ_self (hq : 2 ≤ q) (r : ℝ) :
    logQ q ((q:ℝ)^r) = r := by
  rw [logQ, log_rpow (qpos hq), mul_div_cancel_right₀ _ (log_q_pos hq).ne']

lemma logQ_two (hq : 2 ≤ q) : logQ q 2 ≤ 1 := by
  rw [logQ, div_le_iff₀ (log_q_pos hq), one_mul]
  exact log_le_log (by norm_num) (by exact_mod_cast hq)

lemma logQ_nat (hq : 2 ≤ q) (hn : 0 < n) : logQ q n ≤ n := by
  apply (logQ_mono hq (by positivity) (show (n:ℝ) ≤ 2^n by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)).trans
  rw [logQ_power]
  exact mul_le_of_le_one_right (by positivity) (logQ_two hq)

lemma logQ_prod {ι : Type*} (q : ℕ) (s : Finset ι) (f : ι → ℝ) (hp : ∀ i ∈ s, 0 < f i) :
    logQ q (∏ i ∈ s, f i) = ∑ i ∈ s, logQ q (f i) := by
  unfold logQ
  rw [Real.log_prod _ _ (fun i hi => (hp i hi).ne'), Finset.sum_div]

lemma complexity_ge (hq : 2 ≤ q) (hw : 1 ≤ W) (b : ℕ) (a : ℝ) :
    2 + b ≤ complexity q b a W := by
  unfold complexity
  linarith [logQ_nn hq hw, abs_nonneg a]

def within (W x : ℝ) : Prop := 1 ≤ x * W^2 ∧ x ≤ W^2

lemma within.pos (h : within W x) : 0 < x :=
  pos_of_mul_pos_left (lt_of_lt_of_le one_pos h.1) (sq_nonneg _)

lemma within.bound (h : within W x) (hq : 2 ≤ q) (hw : 1 ≤ W) :
    |logQ q x| ≤ 2 * logQ q W := by
  have hp : 0 < W^2 := pow_pos (lt_of_lt_of_le one_pos hw) _
  have he := logQ_nn hq h.1
  have hs := logQ_mono hq h.pos h.2
  rw [logQ_mul _ h.pos hp, logQ_power] at he
  rw [logQ_power] at hs
  norm_num at he hs
  exact abs_le.mpr ⟨by linarith,hs⟩

end Fluct
