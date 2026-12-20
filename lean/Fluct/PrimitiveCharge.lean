import Fluct.Cyclotomic
import Fluct.Circle
import Fluct.Nearest

open Finset Real

noncomputable section
namespace Fluct

lemma primitive_factor {h : ℕ} (hh : 0 < h) {ξ z : ℂ}
    (hp : IsPrimitiveRoot ξ h) (hz : ‖z‖ = 1)
    (ht : ‖z - ξ‖ ≤ 2 * ‖1 - z^h‖) :
    ‖cy h z‖ ≤ 2 ^ h.totient * ‖1 - z^h‖ := by
  have hm := (mem_primitiveRoots hh).mpr hp
  rw [cy_eq_prod hp, norm_prod, ← hp.card_primitiveRoots, ← prod_const]
  rw [← mul_prod_erase _ _ hm, ← mul_prod_erase _ (fun _ => (2 : ℝ)) hm]
  have he : (∏ v ∈ (primitiveRoots h ℂ).erase ξ, ‖z - v‖) ≤
      ∏ _v ∈ (primitiveRoots h ℂ).erase ξ, (2 : ℝ) := by
    apply prod_le_prod (fun _ _ => norm_nonneg _)
    intro v hv
    have hv' := (mem_primitiveRoots hh).mp (mem_of_mem_erase hv)
    exact (norm_sub_le _ _).trans (by rw [hz, hv'.norm'_eq_one hh.ne']; norm_num)
  exact (mul_le_mul ht he (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))

lemma near_primitive {r : ℚ} {t : ℝ} (he : |r.den * t - r.num| ≤ 1/2) :
    ‖turn t - turn r‖ ≤ 2 * ‖1 - (turn t)^r.den‖ := by
  rw [turn_dist, pow_turn, ← turn_sub_int (r.den * t) r.num]
  have hb := chord_lower he
  have hd : (r.den : ℝ) * (t - r) = (r.den:ℝ)*t - r.num := by
    rw [mul_sub, ← denominator_identity r]
  rw [← hd, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hb
  have hr : 1 ≤ (r.den : ℝ) := by exact_mod_cast r.den_pos
  rw [← hd]
  nlinarith [chord_upper (t - r), abs_nonneg (t - r)]

theorem primitive_charge {r : ℚ} {t : ℝ} (he : |r.den * t - r.num| ≤ 1/2) :
    single (turn t) r.den ≤ loss ‖cy r.den (turn t)‖ + r.den.totient * log 2 := by
  have h2 := log_nonneg (show 1 ≤ (2:ℝ) by norm_num)
  by_cases h : (turn t)^r.den = 1
  · simp only [single, h, sub_self, norm_zero, loss_zero]
    exact add_nonneg (loss_nonneg _) (by positivity)
  · have hn : 0 < ‖1 - (turn t)^r.den‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
    have hb := log_le_log (norm_pos_iff.mpr (cy_ne_of_pow r.den_pos h))
      (primitive_factor r.den_pos (turn_primitive r) (norm_turn t) (near_primitive he))
    rw [log_mul (by positivity) hn.ne', log_pow] at hb
    exact loss_shift (by linarith) (by positivity)

end Fluct
