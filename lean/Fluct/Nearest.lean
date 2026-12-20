import Fluct.Loss
import Mathlib.NumberTheory.DiophantineApproximation.Basic

open Real

noncomputable section
namespace Fluct

def closeRat (t : ℝ) (n : ℕ) : ℚ := Rat.divInt (round (n*t)) n

lemma closeRat_dvd (t : ℝ) (n : ℕ) : (closeRat t n).den ∣ n :=
  Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

lemma denominator_identity (r : ℚ) : (r.den : ℝ) * r = r.num := by
  rw [Rat.cast_def, mul_div_cancel₀ _ (by exact_mod_cast r.den_nz)]

lemma den_error (r : ℚ) (t : ℝ) :
    |(r.den : ℝ) * t - r.num| = r.den * |t - r| := by
  rw [← denominator_identity r, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]

lemma closeRat_mul (t : ℝ) {n : ℕ} (hn : 0 < n) :
    (n:ℝ) * closeRat t n = round (n*t) := by
  unfold closeRat
  rw [Rat.cast_divInt, Int.cast_natCast, mul_div_cancel₀ _ (by positivity)]

lemma closeRat_error (t : ℝ) {n : ℕ} (hn : 0 < n) :
    |(n:ℝ)*t - round (n*t)| = n * |t - closeRat t n| := by
  rw [← closeRat_mul t hn, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]

lemma rat_spacing {r s : ℚ} (hrs : r ≠ s) :
    1 ≤ ((r.den : ℝ)*s.den) * |(r:ℝ)-s| := by
  let a : ℤ := r.num * s.den - s.num * r.den
  have id : (a : ℝ) = ((r.den : ℝ)*s.den) * ((r:ℝ)-s) := by
    unfold a
    push_cast
    rw [← denominator_identity r, ← denominator_identity s]
    ring
  have ha : a ≠ 0 := by
    intro h
    have hs : (r:ℝ) ≠ (s:ℝ) := by exact_mod_cast hrs
    have hr := r.den_pos
    have ht := s.den_pos
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hs) (id.symm.trans (by simp [h]))
  have hb : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast Int.one_le_abs ha
  rwa [id, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ r.den * (s.den:ℝ))] at hb

lemma rat_unique {r s : ℚ} {Y : ℕ} (hr : r.den ≤ Y) (hs : s.den ≤ Y) (t : ℝ)
    (ha : (Y:ℝ)^2 * |t - r| < 1/4) (hb : (Y:ℝ)^2 * |t - s| < 1/4) : r = s := by
  by_contra h
  have hc : (r.den:ℝ) * s.den ≤ (Y:ℝ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul hr hs
  have ht : |(r:ℝ) - s| ≤ |t - r| + |t - s| := by
    rw [abs_sub_comm t (r:ℝ)]
    exact abs_sub_le _ _ _
  have hd := (rat_spacing h).trans (mul_le_mul hc ht (abs_nonneg _) (sq_nonneg _))
  linarith

lemma dirichlet (t : ℝ) {M : ℕ} (hm : 0 < M) :
    ∃ r : ℚ, r.den ≤ 4*M ∧ (4:ℝ)*M*|(r.den:ℝ)*t - r.num| ≤ 1 := by
  obtain ⟨r,hr,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le t
    (show 0 < 4*M by omega)
  refine ⟨r,hd,?_⟩
  rw [den_error, ← mul_assoc]
  have h := r.den_pos
  rw [le_div_iff₀ (by positivity)] at hr
  push_cast at hr
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r.den) (abs_nonneg (t - r))]

end Fluct
