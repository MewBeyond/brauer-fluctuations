import Fluct.Divisors
import Fluct.PowerTail

open Finset Real

noncomputable section
namespace Fluct

lemma tau_submultiplicative {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    tau (m*n) ≤ tau m * tau n := by
  have h : (m*n).divisors ⊆ (m.divisors ×ˢ n.divisors).image (fun p => p.1*p.2) := by
    intro k hk
    obtain ⟨a,b,ha,hb,he⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hk)
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha,hm.ne'⟩,
      Nat.mem_divisors.mpr ⟨hb,hn.ne'⟩⟩,he⟩
  unfold tau
  rw [← Nat.cast_mul,← card_product]
  exact Nat.cast_le.mpr ((card_le_card h).trans card_image_le)

def momentTerm (t : ℝ) (k n : ℕ) := tau n ^ k / (n:ℝ)^(1+t)

lemma momentTerm_nn (t : ℝ) (k n : ℕ) : 0 ≤ momentTerm t k n := by
  unfold momentTerm tau
  positivity

def splitFactor (x : (_ : ℕ) × ℕ) : ℕ × ℕ := (x.2,x.1/x.2)

variable {t : ℝ} {S : Finset ℕ}

lemma splitFactor_inj (S : Finset ℕ) : Set.InjOn splitFactor (S.sigma Nat.divisors) := by
  rintro ⟨m,a⟩ hm ⟨n,b⟩ hn h
  have hx := Nat.dvd_of_mem_divisors (mem_sigma.mp hm).2
  have hy := Nat.dvd_of_mem_divisors (mem_sigma.mp hn).2
  have he : m = n := (Nat.mul_div_cancel' hx).symm.trans ((congrArg (fun p => p.1*p.2)
    h).trans (Nat.mul_div_cancel' hy))
  have hab : a = b := congrArg Prod.fst h
  rw [he,hab]

lemma splitFactor_subset (S : Finset ℕ) :
    (S.sigma Nat.divisors).image splitFactor ⊆
      Icc 1 (S.sup id) ×ˢ Icc 1 (S.sup id) := by
  intro p hp
  obtain ⟨⟨n,d⟩,hd,rfl⟩ := mem_image.mp hp
  obtain ⟨hn,he⟩ := mem_sigma.mp hd
  have h1 := Nat.pos_of_mem_divisors he
  have h2 := Nat.divisor_le he
  have h3 : n ≤ S.sup id := le_sup (f := id) hn
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨h1,h2.trans h3⟩,
    mem_Icc.mpr ⟨Nat.div_pos h2 h1,(Nat.div_le_self _ _).trans h3⟩⟩

lemma momentTerm_split {n d : ℕ} (hd : d ∈ n.divisors) (k : ℕ) (t : ℝ) :
    momentTerm t k n ≤ momentTerm t k d * momentTerm t k (n/d) := by
  have hh := Nat.pos_of_mem_divisors hd
  have ht := tau_submultiplicative hh (Nat.div_pos (Nat.divisor_le hd) hh)
  have hu := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  rw [hu] at ht
  rw [momentTerm,momentTerm,momentTerm,div_mul_div_comm,← mul_pow,
    ← Real.mul_rpow (by positivity) (by positivity),← Nat.cast_mul,hu]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by unfold tau; positivity) ht k)
    (by positivity)

lemma moment_step (S : Finset ℕ) (t : ℝ) (k : ℕ) :
    ∑ n ∈ S, momentTerm t (k+1) n ≤ (∑ n ∈ Icc 1 (S.sup id), momentTerm t k n)^2 := by
  have hm (n : ℕ) :
      momentTerm t (k+1) n = ∑ _ ∈ n.divisors, momentTerm t k n := by
    rw [sum_const,nsmul_eq_mul,momentTerm,momentTerm,pow_succ]
    unfold tau
    ring
  let f := fun p : ℕ × ℕ => momentTerm t k p.1 * momentTerm t k p.2
  have he : ∑ p ∈ (Icc 1 (S.sup id) ×ˢ Icc 1 (S.sup id)), f p =
      (∑ n ∈ Icc 1 (S.sup id), momentTerm t k n)^2 := by
    rw [sum_product,sq,sum_mul]
    exact sum_congr rfl fun i _ => (mul_sum (Icc 1 (S.sup id)) (momentTerm t k) (momentTerm t k i)).symm
  simp_rw [hm]
  rw [← he,sum_sigma' (σ := fun _ => ℕ) S Nat.divisors (fun n _ => momentTerm t k n)]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (splitFactor_subset S)
    (f := f) (fun _ _ _ => mul_nonneg (momentTerm_nn ..) (momentTerm_nn ..)))
  rw [sum_image (splitFactor_inj S)]
  exact sum_le_sum fun _ h => momentTerm_split (mem_sigma.mp h).2 k t

theorem moment_series (ht : 0 < t) (S : Finset ℕ) (k : ℕ) :
    ∑ n ∈ S, momentTerm t k n ≤ (1+1/t)^(2^k:ℕ) := by
  induction k generalizing S with
  | zero =>
    simp only [pow_zero,pow_one,momentTerm]
    exact ((Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1+t)).sum_le_tsum S
      (fun _ _ => by positivity)).trans (power_series_bound ht)
  | succ k ih =>
    rw [pow_succ (2:ℕ),pow_mul]
    exact (moment_step S t k).trans (pow_le_pow_left₀
      (sum_nonneg (fun _ _ => momentTerm_nn ..)) (ih _) 2)

end Fluct
