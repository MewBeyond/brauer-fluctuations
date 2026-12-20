import Fluct.Loss
import Mathlib.Data.Nat.Totient

open Finset

noncomputable section
namespace Fluct

def mass (H : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ h ∈ H, if h ∣ n then w h else 0

def divSum (H : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ := mass H w n / n

def ordinary (h : ℕ) : ℝ := h
def primitive (h : ℕ) : ℝ := h.totient

def Positive (H : Finset ℕ) := ∀ h ∈ H, 0 < h

lemma mass_nonneg {H : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ h ∈ H, 0 ≤ w h) (n : ℕ) :
    0 ≤ mass H w n := by
  refine sum_nonneg fun h hh => ?_
  split
  · exact hw h hh
  · exact le_rfl

lemma divSum_nonneg {H : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ h ∈ H, 0 ≤ w h) (n : ℕ) :
    0 ≤ divSum H w n :=
  div_nonneg (mass_nonneg hw n) (Nat.cast_nonneg _)

lemma mass_single {H : Finset ℕ} {w : ℕ → ℝ} {h n : ℕ}
    (hw : ∀ j ∈ H, 0 ≤ w j) (hh : h ∈ H) (hd : h ∣ n) :
    w h ≤ mass H w n := by
  unfold mass
  let f := fun j => if j ∣ n then w j else 0
  have h0 (j) (hj : j ∈ H) : 0 ≤ f j := by
    unfold f
    split
    · exact hw j hj
    · exact le_rfl
  exact (if_pos hd : f h = w h).symm.le.trans (single_le_sum h0 hh)

lemma mass_combine {b : ℕ} {H : Finset ℕ} (n : ℕ) (f : Fin b → ℕ → ℝ) (w : ℕ → ℝ)
    {K : ℝ} (hf : ∀ h ∈ H, ∑ i, f i h ≤ K * w h) :
    ∑ i, mass H (f i) n ≤ K * mass H w n := by
  unfold mass
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro h hh
  by_cases hd : h ∣ n
  · simpa only [if_pos hd] using hf h hh
  · simp [hd]

lemma mass_ordinary_nn (H : Finset ℕ) (n : ℕ) : 0 ≤ mass H ordinary n :=
  mass_nonneg (fun _ _ => Nat.cast_nonneg _) n

lemma mass_primitive_nn (H : Finset ℕ) (n : ℕ) : 0 ≤ mass H primitive n :=
  mass_nonneg (fun _ _ => Nat.cast_nonneg _) n

end Fluct
