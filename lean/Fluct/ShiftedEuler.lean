import Fluct.PrimeLogs
import Fluct.PrimeFilter
import Fluct.PowerTail

open Real Finset

noncomputable section
namespace Fluct.Gal

def eulerTerm (s : ℝ) (p : ℕ) := 1 - 1 / (p:ℝ)^s

lemma euler_pos {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 0 < s) : 0 < eulerTerm s p := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have he := Real.one_lt_rpow h hs
  exact sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith))

lemma shift_cost {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 < t) :
    log (eulerTerm (1+t) p / eulerTerm 1 p) ≤ t * (log p / ((p:ℝ)-1)) := by
  have hv : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hb : 0 < (p:ℝ) := by linarith
  have h1 : (p:ℝ)-1 > 0 := by linarith
  have h2 := euler_pos hp (show (0:ℝ) < 1 by norm_num)
  have h3 := log_le_sub_one_of_pos (show 0 < ((p:ℝ)^t)⁻¹ by positivity)
  rw [log_inv, log_rpow hb] at h3
  apply (log_le_sub_one_of_pos (div_pos (euler_pos hp (by linarith)) h2)).trans
  have id : eulerTerm (1+t) p / eulerTerm 1 p - 1 =
      (1-((p:ℝ)^t)⁻¹) / ((p:ℝ)-1) := by
    unfold eulerTerm
    rw [Real.rpow_add hb, Real.rpow_one]
    have hw : 1 - 1/(p:ℝ) ≠ 0 := by simpa [eulerTerm] using h2.ne'
    field_simp
    ring
  rw [id, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) h1.le

lemma shifted {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) {t : ℝ} (ht : 0 < t) :
    (∏ p ∈ P, eulerTerm (1+t) p)⁻¹ ≤ 1 + 1/t := by
  have he := euler_minorant hP (show 1 < 1+t by linarith)
  have hp : 0 < ∏ p ∈ P, eulerTerm (1+t) p :=
    prod_pos fun p h => euler_pos (hP _ h) (by positivity)
  rw [inv_le_iff_one_le_mul₀ hp, mul_comm (1 + 1/t)]
  exact he.trans (mul_le_mul_of_nonneg_left (power_series_bound ht) hp.le)

theorem mertens {P : Finset ℕ} {L : ℕ} (hl : 2 ≤ L) (hP : ∀ p ∈ P, Nat.Prime p)
    (hs : ∀ p ∈ P, p ≤ L) :
    (∏ p ∈ P, eulerTerm 1 p)⁻¹ ≤ exp 4 * (1 + log L) := by
  have h := log_q_pos hl
  let t := 1/log L
  have ht : 0 < t := by unfold t; positivity
  let f := fun p => eulerTerm (1+t) p / eulerTerm 1 p
  have hf (p) (hp : p ∈ P) : 0 < f p :=
    div_pos (euler_pos (hP p hp) (by linarith)) (euler_pos (hP p hp) one_pos)
  have hh : ∏ p ∈ P, f p ≤ exp 4 := by
    apply (log_le_iff_le_exp (prod_pos hf)).mp
    rw [log_prod P f (fun p hp => (hf p hp).ne')]
    apply (sum_le_sum (fun p hp => shift_cost (hP p hp) ht)).trans
    rw [← mul_sum]
    apply (mul_le_mul_of_nonneg_left (prime_logs (by omega : 0 < L) hP hs) ht.le).trans
    unfold t
    exact le_of_eq (by field_simp)
  have he := shifted hP ht
  have hid : 1/t = log L := by simp [t]
  rw [hid] at he
  have hn : 0 < ∏ p ∈ P, eulerTerm (1+t) p := prod_pos fun p hp =>
    euler_pos (hP _ hp) (by positivity)
  apply le_trans _ (mul_le_mul hh he (inv_pos.mpr hn).le (exp_pos _).le)
  unfold f
  rw [prod_div_distrib, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hn.ne', one_mul]

end Fluct.Gal
