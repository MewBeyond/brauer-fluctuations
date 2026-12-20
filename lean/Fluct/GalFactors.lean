import Fluct.GalPartition
import Fluct.SquareKernel

open Finset

noncomputable section
namespace Fluct.Gal

def weight (u : Bool) := if u then primitive else ordinary
def support (H : Finset ℕ) := H.biUnion Nat.primeFactors

variable {P H : Finset ℕ} {a b : ℕ}

lemma good_support (H : Finset ℕ) : ∀ p ∈ support H, Nat.Prime p := by
  intro p hp
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hp
  exact Nat.prime_of_mem_primeFactors h

lemma in_support (ha : a ∈ H) : a.primeFactors ⊆ support H :=
  fun _ hp => mem_biUnion.mpr ⟨a,ha,hp⟩

lemma outside (ha : a.primeFactors ⊆ P) {p : ℕ} (hp : p ∉ P) : a.factorization p = 0 := by
  by_contra he
  exact hp (ha (Finsupp.mem_support_iff.mpr he))

lemma separates (h : Positive H) : separate (support H) H := by
  intro a ha b hb he
  apply Nat.factorization_inj (h a ha).ne' (h b hb).ne'
  ext p
  by_cases hp : p ∈ support H
  · exact he p hp
  · rw [outside (in_support ha) hp, outside (in_support hb) hp]

lemma prod_power (ha : 0 < a) (hs : a.primeFactors ⊆ P) :
    ∏ p ∈ P, (p:ℝ)^(a.factorization p) = (a:ℝ) := by
  have h := Nat.factorization_prod_pow_eq_self ha.ne'
  rw [Finsupp.prod_of_support_subset _ hs _ (by simp)] at h
  exact_mod_cast h

lemma prod_weight (u : Bool) (ha : 0 < a) (hs : a.primeFactors ⊆ P) :
    ∏ p ∈ P, (wt u (1/p) (a.factorization p) * (p:ℝ)^(a.factorization p)) = weight u a := by
  rw [prod_mul_distrib, prod_power ha hs]
  cases u with
  | false => simp [weight,ordinary,wt]
  | true =>
    have he : ∏ p ∈ P, wt true (1/p) (a.factorization p) =
        ∏ p ∈ a.primeFactors, (1 - (p:ℝ)⁻¹) := by
      rw [← Finset.prod_subset hs (f := fun p : ℕ => wt true (1/p) (a.factorization p)) (by
        intro p _ hp
        simp [wt, outside (Subset.refl a.primeFactors) hp])]
      apply prod_congr rfl
      intro p hp
      have hv : a.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
      simp [wt, hv]
    rw [he, mul_comm]
    have hx := congrArg (fun t : ℚ => (t:ℝ)) (Nat.totient_eq_mul_prod_factors a)
    simpa [weight,primitive] using hx.symm

lemma one_prime_identity (u : Bool) (i j p : ℕ) (hp : p.Prime) :
    entry u (1/p) i j = (wt u (1/p) i * (p:ℝ)^i) *
      (wt u (1/p) j * (p:ℝ)^j) / ((p:ℝ)^(max i j))^2 := by
  have h := hp.pos
  unfold entry
  rw [div_pow, one_pow, ← pow_mul, ← mul_div_assoc, mul_one,
    div_eq_div_iff (by positivity) (by positivity),
    show max i j * 2 = i+j+sep i j by unfold sep; omega, pow_add, pow_add]
  ring

lemma pair_identity (u : Bool) (hp : ∀ p ∈ P, Nat.Prime p)
    (ha : 0 < a) (hb : 0 < b) (sa : a.primeFactors ⊆ P) (sb : b.primeFactors ⊆ P) :
    pairProd u P a b = kernel (weight u) a b := by
  have hL : (Nat.lcm a b).primeFactors ⊆ P := by
    intro p h
    have he : (Nat.lcm a b).factorization p ≠ 0 := Finsupp.mem_support_iff.mp h
    by_contra hv
    simp [Nat.factorization_lcm ha.ne' hb.ne', outside sa hv, outside sb hv] at he
  rw [kernel, ← prod_weight u ha sa, ← prod_weight u hb sb, ← prod_power (Nat.lcm_pos ha hb) hL,
    ← Finset.prod_pow, ← prod_mul_distrib, ← prod_div_distrib]
  apply prod_congr rfl
  intro p h
  rw [Nat.factorization_lcm ha.ne' hb.ne']
  exact one_prime_identity u _ _ p (hp p h)

lemma rect_kernel (u : Bool) (h : Positive H) :
    rect u (support H) H H = ∑ a ∈ H, ∑ b ∈ H, kernel (weight u) a b :=
  sum_congr rfl fun a ha => sum_congr rfl fun b hb =>
    pair_identity u (good_support H) (h a ha) (h b hb) (in_support ha) (in_support hb)

end Fluct.Gal
