import Fluct.Loss
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.RootsOfUnity.Complex

open Real
open Complex (I)

noncomputable section
namespace Fluct

def turn (t : ℝ) := Complex.exp (↑t * (2 * (π : ℂ) * I))

lemma norm_turn (t : ℝ) : ‖turn t‖ = 1 := by
  unfold turn
  have he : (t : ℂ) * (2 * (π : ℂ) * I) = ↑(t * (2 * π)) * I := by
    push_cast
    ring
  rw [he, Complex.norm_exp_ofReal_mul_I]

lemma pow_turn (t : ℝ) (n : ℕ) : (turn t)^n = turn (n * t) := by
  unfold turn
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

lemma turn_int (m : ℤ) : turn m = 1 := by
  simp [turn]

lemma turn_sub (t u : ℝ) : turn (t-u) = turn t / turn u := by
  simp only [turn, Complex.ofReal_sub, sub_mul, Complex.exp_sub]

lemma turn_sub_int (t : ℝ) (m : ℤ) : turn (t-m) = turn t := by
  rw [turn_sub, turn_int, div_one]

lemma turn_dist (t u : ℝ) : ‖turn t - turn u‖ = ‖1 - turn (t-u)‖ := by
  rw [turn_sub, norm_sub_rev (1 : ℂ), div_sub_one (show turn u ≠ 0 from Complex.exp_ne_zero _),
    norm_div, norm_turn, div_one]

lemma turn_angle {z : ℂ} (hz : ‖z‖ = 1) : ∃ t : ℝ, z = turn t := by
  refine ⟨z.arg / (2*π), ?_⟩
  have hh := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at hh
  refine hh.symm.trans ?_
  unfold turn
  congr 1
  push_cast
  have hn : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp

lemma turn_primitive (r : ℚ) : IsPrimitiveRoot (turn r) r.den := by
  have hp := (Complex.isPrimitiveRoot_exp r.den r.den_nz).zpow_of_gcd_eq_one r.num
    (by simpa [Int.gcd] using r.reduced.gcd_eq_one)
  rw [← Complex.exp_int_mul] at hp
  convert hp using 2
  unfold turn
  rw [Rat.cast_def]
  push_cast
  ring_nf

lemma norm_turn_sin (t : ℝ) : ‖1 - turn t‖ = 2 * |sin (π*t)| := by
  let x : ℝ := π*t
  let z : ℂ := (x : ℂ) * I
  have he : turn t = Complex.exp z * Complex.exp z := by
    rw [← Complex.exp_add]
    unfold turn z x
    push_cast
    ring_nf
  have hsub : Complex.exp z - Complex.exp (-z) = 2 * (sin x : ℂ) * I := by
    unfold z
    rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_sin]
    ring
  have hfac : turn t - 1 = Complex.exp z * (2 * (sin x : ℂ) * I) := by
    rw [← hsub, mul_sub, ← Complex.exp_add z (-z), add_neg_cancel, Complex.exp_zero, he]
  rw [norm_sub_rev, hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
    Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  norm_num [x]

lemma chord_sin {t : ℝ} (h : |t| ≤ 1/2) : ‖1 - turn t‖ = 2 * sin (π * |t|) := by
  have hs : 0 ≤ sin (π * |t|) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
  rw [norm_turn_sin, ← abs_of_nonneg hs]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, mul_neg, sin_neg, abs_neg]

lemma chord_lower {t : ℝ} (h : |t| ≤ 1/2) : 4 * |t| ≤ ‖1 - turn t‖ := by
  rw [chord_sin h]
  have hs := mul_le_sin (x := π * |t|) (by positivity) (by nlinarith [pi_pos])
  rw [← mul_assoc, div_mul_cancel₀ _ pi_pos.ne'] at hs
  linarith

lemma chord_upper (t : ℝ) : ‖1 - turn t‖ ≤ 8 * |t| := by
  rw [norm_turn_sin]
  have h : |sin (π*t)| ≤ |π*t| := abs_sin_le_abs
  rw [abs_mul, abs_of_pos pi_pos] at h
  nlinarith [pi_lt_four, abs_nonneg t]

lemma chord_mono {s t : ℝ} (h : |s| ≤ |t|) (ht : |t| ≤ 1/2) :
    ‖1 - turn s‖ ≤ ‖1 - turn t‖ := by
  rw [chord_sin ht, chord_sin (h.trans ht)]
  have hs := sin_le_sin_of_le_of_le_pi_div_two (x := π * |s|) (y := π * |t|)
    (by nlinarith [pi_pos, abs_nonneg s]) (by nlinarith [pi_pos])
    (mul_le_mul_of_nonneg_left h pi_pos.le)
  linarith

end Fluct
