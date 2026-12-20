import Fluct.Logarithm

open Real Finset
open scoped Classical

noncomputable section
namespace Fluct

def skipNorm (x : ℂ) : ℝ := if x = 0 then 1 else ‖x‖
def special {b : ℕ} (z : Fin b → AC) (n : ℕ) :=
  ∏ i, skipNorm (1 - incl (z i)^n)

variable {b n q : ℕ} {z : Fin b → AC} {a W : ℝ}

lemma skipNorm_pos (x : ℂ) : 0 < skipNorm x := by
  unfold skipNorm
  split
  · exact one_pos
  · exact norm_pos_iff.mpr (by assumption)

lemma log_skipNorm (x : ℂ) : log (skipNorm x) = log ‖x‖ := by
  by_cases he : x = 0 <;> simp [skipNorm, he]

lemma special_pos (z : Fin b → AC) (n : ℕ) : 0 < special z n :=
  prod_pos fun _ _ => skipNorm_pos _

lemma special_log (q : ℕ) (z : Fin b → AC) (n : ℕ) :
    logQ q (special z n) = (∑ i, log ‖1 - incl (z i)^n‖) / log q := by
  rw [special, logQ, Real.log_prod _ _ (fun _ _ => (skipNorm_pos _).ne')]
  simp only [log_skipNorm]

theorem special_estimates (hw : Weil q z) (n : ℕ) :
    -(total z n / log q) ≤ logQ q (special z n) ∧ logQ q (special z n) ≤ b := by
  rw [special_log, ← neg_div, total, ← sum_neg_distrib]
  constructor
  · apply div_le_div_of_nonneg_right _ (log_q_pos hw.1).le
    exact sum_le_sum fun i _ => neg_le.mp (neg_log_le_loss _)
  · apply (div_le_iff₀ (log_q_pos hw.1)).mpr
    apply sum_const_fin
    intro i
    exact (log_norm_upper (by norm_num) (chord_bound (hw.2.1 i) n)).trans
      (log_le_log (by norm_num) (by exact_mod_cast hw.1))

/-- A two-sided special-value identity in degree n. -/
structure Law (q : ℕ) {b : ℕ} (z : Fin b → AC) (a W : ℝ) (n : ℕ) (B D J : ℝ) : Prop where
  size : 1 ≤ B
  comparison : within W (J/D)
  value : ∃ η : ℝ, within W η ∧ B*D = (q:ℝ)^((n:ℝ)*a) * special z n * η

variable {B D J : ℝ}

lemma Law.logs (h : Law q z a W n B D J) (hw : Weil q z) (hW : 1 ≤ W) (hd : 1 ≤ D) :
    |logQ q J - logQ q D| ≤ 2 * logQ q W ∧
    |logQ q B + logQ q D - ((n:ℝ)*a + logQ q (special z n))| ≤ 2 * logQ q W := by
  have hq := qpos hw.1
  have hp : 0 < D := one_pos.trans_le hd
  have hj : 0 < J := (div_pos_iff_of_pos_right hp).mp h.comparison.pos
  constructor
  · rw [← logQ_div q hj hp]
    exact h.comparison.bound hw.1 hW
  · obtain ⟨η,hu,he⟩ := h.value
    have hs := special_pos z n
    rw [← logQ_mul q (one_pos.trans_le h.size) hp, he,
      logQ_mul q (by positivity) hu.pos, logQ_mul q (by positivity) hs, logQ_self hw.1,
      add_sub_cancel_left]
    exact hu.bound hw.1 hW

lemma Law.rough (h : Law q z a W n B D J) (hw : Weil q z) (hW : 1 ≤ W) (hd : 1 ≤ D) :
    logQ q D ≤ n*|a| + b + 2*logQ q W := by
  have ht := (le_abs_self _).trans (h.logs hw hW hd).2
  linarith [logQ_nn hw.1 h.size,(special_estimates hw n).2,
    mul_le_mul_of_nonneg_left (le_abs_self a) (Nat.cast_nonneg (α := ℝ) n)]

theorem Law.envelope (h : Law q z a W n B D J) (hw : Weil q z) (hW : 1 ≤ W)
    (hd : 1 ≤ D) {C : ℝ} (hc : complexity q b a W ≤ C) :
    |logQ q B - n*a| + |logQ q J| ≤ 4*C + total z n / log q + 2*logQ q D := by
  obtain ⟨he,hf⟩ := h.logs hw hW hd
  have hs := special_estimates hw n
  have hp := div_nonneg (total_nonneg z n) (log_q_pos hw.1).le
  have hl := logQ_nn hw.1 hd
  have hu : |logQ q B - n*a| ≤ b + total z n / log q + 2*logQ q W + logQ q D := by
    rw [abs_le] at hf ⊢
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) b]
  have hv : |logQ q J| ≤ 2*logQ q W + logQ q D := by
    rw [abs_le] at he ⊢
    constructor <;> linarith
  unfold complexity at hc
  linarith [abs_nonneg a,Nat.cast_nonneg (α := ℝ) b]

end Fluct
