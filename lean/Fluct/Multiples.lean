import Fluct.KernelSum

open Finset

noncomputable section
namespace Fluct

lemma multiples {h : ℕ} (hh : 0 < h) (M : ℕ) :
    {n ∈ Icc 1 M | h ∣ n} = (Icc 1 (M/h)).image (fun k => k*h) := by
  ext n
  simp only [mem_filter, mem_Icc, mem_image, Nat.le_div_iff_mul_le hh]
  constructor
  · rintro ⟨⟨hn,hu⟩,k,rfl⟩
    refine ⟨k, ⟨?_, by rwa [mul_comm]⟩, Nat.mul_comm _ _⟩
    by_contra! hs
    simp [show k = 0 by omega] at hn
  · rintro ⟨k,⟨hk,hu⟩,rfl⟩
    exact ⟨⟨Nat.mul_pos hk hh,hu⟩,dvd_mul_left _ _⟩

lemma sum_multiples {h : ℕ} (hh : 0 < h) (M : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 1 M, (if h ∣ n then f n else 0) = ∑ k ∈ Icc 1 (M/h), f (k*h) := by
  rw [← sum_filter, multiples hh, sum_image]
  exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hh e

lemma sum_div_weight {h : ℕ} (hh : 0 < h) (M : ℕ) :
    ∑ n ∈ Icc 1 M, (if h ∣ n then (h:ℝ) else 0) ≤ M := by
  rw [sum_multiples hh M (fun _ => h), sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  exact_mod_cast Nat.div_mul_le_self M h

lemma mean_mass {H : Finset ℕ} (hp : Positive H) (M : ℕ) :
    ∑ n ∈ Icc 1 M, mass H ordinary n ≤ (H.card:ℝ) * M := by
  unfold mass ordinary
  rw [sum_comm]
  simpa using sum_le_card_nsmul H _ (M:ℝ) (fun h hh => sum_div_weight (hp h hh) M)

end Fluct
