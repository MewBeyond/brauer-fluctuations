import Mathlib.Analysis.PSeries
import Fluct.Loss

open Finset Real

noncomputable section
namespace Fluct.Gal

def sifted (P : Finset ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  if ∀ p ∈ P, ¬ p ∣ n then 1 / (n:ℝ)^s else 0

variable {P : Finset ℕ} {p : ℕ} {s a : ℝ}

lemma sifted_nonneg (P : Finset ℕ) (s : ℝ) (n : ℕ) : 0 ≤ sifted P s n := by
  unfold sifted
  split <;> positivity

lemma sifted_mul (hP : ∀ j ∈ P, Nat.Prime j) (hp : p.Prime) (hn : p ∉ P) (s : ℝ) (n : ℕ) :
    sifted P s (n*p) = sifted P s n / (p:ℝ)^s := by
  have hh : (∀ j ∈ P, ¬ j ∣ n*p) ↔ (∀ j ∈ P, ¬ j ∣ n) := by
    constructor
    · intro h j hj hv
      exact h j hj (dvd_mul_of_dvd_left hv p)
    · intro h j hj hv
      rcases (hP _ hj).dvd_mul.mp hv with he | he
      · exact h j hj he
      · exact hn (((Nat.prime_dvd_prime_iff_eq (hP j hj) hp).mp he) ▸ hj)
  unfold sifted
  simp only [hh]
  split
  · rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    ring
  · rw [zero_div]

lemma sifted_step (hP : ∀ j ∈ P, Nat.Prime j) (hp : p.Prime) (hn : p ∉ P)
    (hs : HasSum (sifted P s) a) :
    HasSum (sifted (insert p P) s) ((1 - 1 / (p:ℝ)^s) * a) := by
  have hi : Function.Injective (fun n => n*p) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_right hp.pos e
  have hv : HasSum (fun n : ℕ => if p ∣ n then sifted P s n else 0) (a / (p:ℝ)^s) := by
    apply (hi.hasSum_iff ?_).mp
    · convert hs.div_const ((p:ℝ)^s) using 1
      funext n
      simp only [Function.comp_apply, if_pos (dvd_mul_left p n), sifted_mul hP hp hn]
    · intro n hh
      exact if_neg (fun h => by
        obtain ⟨k,rfl⟩ := h
        exact hh ⟨k,mul_comm _ _⟩)
  convert hs.sub hv using 1
  · funext n
    by_cases he : p ∣ n <;> simp [sifted, he]
  · ring

theorem sifted_series (hP : ∀ j ∈ P, Nat.Prime j) (hs : 1 < s) :
    HasSum (sifted P s) ((∏ p ∈ P, (1 - 1/(p:ℝ)^s)) * ∑' n : ℕ, 1/(n:ℝ)^s) := by
  induction P using Finset.induction_on with
  | empty =>
    rw [show sifted ∅ s = (fun n : ℕ => 1/(n:ℝ)^s) by ext; simp [sifted], prod_empty, one_mul]
    exact (Real.summable_one_div_nat_rpow.mpr hs).hasSum
  | @insert p P hp ih =>
    have hQ (j) (hj : j ∈ P) := hP j (mem_insert_of_mem hj)
    rw [prod_insert hp, mul_assoc]
    exact sifted_step hQ (hP p (mem_insert_self _ _)) hp (ih hQ)

lemma euler_minorant (hP : ∀ j ∈ P, Nat.Prime j) (hs : 1 < s) :
    1 ≤ (∏ p ∈ P, (1 - 1/(p:ℝ)^s)) * ∑' n : ℕ, 1/(n:ℝ)^s := by
  have he := sifted_series hP hs
  have ht := he.summable.sum_le_tsum {1} (fun n _ => sifted_nonneg P s n)
  have h1 : ∀ p ∈ P, ¬ p ∣ 1 := fun p hp => (hP p hp).not_dvd_one
  rw [he.tsum_eq, sum_singleton, sifted, if_pos h1, Nat.cast_one, Real.one_rpow, div_one] at ht
  exact ht

end Fluct.Gal
