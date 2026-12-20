import Fluct.KernelSum
import Mathlib.NumberTheory.ArithmeticFunction

open Finset

noncomputable section
namespace Fluct

def localPhi (p e : ℕ) := p^(e-1)*(p-1)
def smallFactor (p : ℕ) := if p = 2 then 2 else 1

lemma local_tau {p e : ℕ} (hp : 2 ≤ p) (he : e ≠ 0) :
    e+1 ≤ smallFactor p * localPhi p e := by
  have hb : 2 ≤ smallFactor p * (p-1) := by unfold smallFactor; split <;> omega
  apply le_trans (Nat.lt_two_pow_self (n := e))
  rw [show 2^e = 2 * 2^(e-1) by
    conv => lhs; rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero he)]
    rw [pow_succ', Nat.pred_eq_sub_one]]
  exact (Nat.mul_le_mul hb (Nat.pow_le_pow_left hp _)).trans (by unfold localPhi; exact le_of_eq (by ring))

lemma local_square {p e : ℕ} (hp : 2 ≤ p) (he : e ≠ 0) :
    p^e ≤ smallFactor p * localPhi p e ^ 2 := by
  have hb : p ≤ smallFactor p * (p-1)^2 := by
    unfold smallFactor
    split
    · subst p; norm_num
    · have h : 2 ≤ p-1 := by omega
      nlinarith [show p = p-1+1 by omega]
  have ht : p^(e-1) ≤ (p^(e-1))^2 := by
    exact Nat.le_self_pow (by decide) _
  rw [show p^e = p * p^(e-1) by
    conv => lhs; rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero he)]
    rw [pow_succ', Nat.pred_eq_sub_one]]
  apply le_trans (Nat.mul_le_mul hb ht)
  unfold localPhi
  exact le_of_eq (by ring)

lemma prod_small (S : Finset ℕ) : ∏ p ∈ S, smallFactor p ≤ 2 := by
  unfold smallFactor
  rw [Finset.prod_ite_one _ _ (by intros; omega)]
  split <;> omega

lemma phi_prod {h : ℕ} (hh : 0 < h) :
    ∏ p ∈ h.primeFactors, localPhi p (h.factorization p) = h.totient := by
  rw [Nat.totient_eq_prod_factorization hh.ne', Nat.prod_factorization_eq_prod_primeFactors]
  rfl

lemma tau_totient {h : ℕ} (hh : 0 < h) : h.divisors.card ≤ 2*h.totient := by
  rw [Nat.card_divisors hh.ne']
  apply le_trans (prod_le_prod' fun p hp =>
    local_tau (Nat.prime_of_mem_primeFactors hp).two_le
      (show h.factorization p ≠ 0 from Finsupp.mem_support_iff.mp hp))
  rw [prod_mul_distrib, phi_prod hh]
  exact Nat.mul_le_mul_right _ (prod_small _)

lemma square_totient {h : ℕ} (hh : 0 < h) : h ≤ 2*h.totient^2 := by
  have hd := Nat.factorization_prod_pow_eq_self hh.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at hd
  apply le_trans hd.symm.le
  apply le_trans (prod_le_prod' fun p hp =>
    local_square (Nat.prime_of_mem_primeFactors hp).two_le
      (show h.factorization p ≠ 0 from Finsupp.mem_support_iff.mp hp))
  rw [prod_mul_distrib, prod_pow, phi_prod hh]
  exact Nat.mul_le_mul_right _ (prod_small _)

end Fluct
