import Fluct.Multiples
import Mathlib.NumberTheory.ArithmeticFunction

open Real Finset

noncomputable section
namespace Fluct.Gal

variable {P : Finset ℕ} {L : ℕ}

lemma logs_of_divisors (hP : ∀ p ∈ P, Nat.Prime p) {m : ℕ} (hm : 0 < m) :
    ∑ p ∈ P, (if p ∣ m then log (p:ℝ) else 0) ≤ log m := by
  rw [← sum_filter]
  let T := P.filter (fun p => p ∣ m)
  have hT : T ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hP p hp,hd,hm.ne'⟩
  have hd : (∏ p ∈ T, p) ∣ m := (prod_dvd_prod_of_subset T m.primeFactors id hT).trans
    (Nat.prod_primeFactors_dvd m)
  have hp (p) (h : p ∈ T) : 0 < (p:ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (hT h)).pos
  rw [← Real.log_prod T (fun p => (p:ℝ)) (fun p h => (hp p h).ne')]
  exact Real.log_le_log (prod_pos hp) (by rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd hm hd)

lemma log_count {p : ℕ} (hp : p.Prime) (hl : p ≤ L) :
    (L:ℝ) * (log p / ((p:ℝ)-1)) ≤
      4 * ∑ m ∈ Icc 1 L, (if p ∣ m then log (p:ℝ) else 0) := by
  rw [sum_multiples hp.pos L (fun _ => log p), sum_const, nsmul_eq_mul, Nat.card_Icc,
    Nat.add_sub_cancel]
  have ht := Nat.div_add_mod L p
  have hr := Nat.mod_lt L hp.pos
  have hq : 1 ≤ L/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa)
  have he : L ≤ 2 * p * (L/p) := by nlinarith
  have hv : (L:ℝ) ≤ 2 * p * ((L/p : ℕ):ℝ) := by exact_mod_cast he
  have h1 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h2 : (L:ℝ) ≤ 4 * ((L/p : ℕ):ℝ) * ((p:ℝ)-1) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (L/p)) (sub_nonneg.mpr h1)]
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  linarith only [mul_le_mul_of_nonneg_right h2 (log_nonneg (by linarith : (1:ℝ) ≤ p))]

lemma prime_logs (hl : 0 < L) (hP : ∀ p ∈ P, Nat.Prime p) (hs : ∀ p ∈ P, p ≤ L) :
    ∑ p ∈ P, log p / ((p:ℝ)-1) ≤ 4 * log L := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (L:ℝ))
  rw [mul_sum]
  apply (sum_le_sum (fun p h => log_count (hP p h) (hs _ h))).trans
  rw [← mul_sum, sum_comm]
  have h (m) (hm : m ∈ Icc 1 L) :
      ∑ p ∈ P, (if p ∣ m then log (p:ℝ) else 0) ≤ log L :=
    (logs_of_divisors hP (mem_Icc.mp hm).1).trans (log_le_log
      (by exact_mod_cast (mem_Icc.mp hm).1) (by exact_mod_cast (mem_Icc.mp hm).2))
  apply (mul_le_mul_of_nonneg_left (sum_le_sum h) (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  exact le_of_eq (by ring)

end Fluct.Gal
