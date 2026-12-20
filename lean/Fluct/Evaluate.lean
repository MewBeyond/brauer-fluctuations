import Fluct.Integral
import Fluct.Loss

open Real Finset
open scoped Classical

noncomputable section
namespace Fluct

variable {b q : ℕ} {z : Fin b → AC}

def skipZero (x : AC) : AC := if x = 0 then 1 else x

lemma skipZero_ne (x : AC) : skipZero x ≠ 0 := by
  unfold skipZero
  split <;> simp_all

lemma skipZero_map (σ : AC ≃ₐ[ℚ] AC) (x : AC) : σ (skipZero x) = skipZero (σ x) := by
  simp [skipZero, apply_ite σ]

lemma skipZero_log (x : AC) : log ‖incl (skipZero x)‖ = log ‖incl x‖ := by
  by_cases hx : x = 0 <;> simp [skipZero, hx]

lemma int_nat (q : ℕ) : IsIntegral ℤ (q : AC) := by
  simpa using (isIntegral_algebraMap (A := AC) (x := (q : ℤ)))

lemma joint_evaluation (hw : Weil q z) (f : AC → AC) (k : ℕ) {T : ℝ}
    (hi : ∀ i, IsIntegral ℤ ((q : AC)^k * f (z i)))
    (hg : ∀ (σ : AC ≃ₐ[ℚ] AC) x, σ (f x) = f (σ x))
    (ht : 0 ≤ T) (hb : ∀ i, log ‖incl (f (z i))‖ ≤ T) :
    ∑ i, loss ‖incl (f (z i))‖ ≤ b * (k * log q + T) := by
  have hq : 0 < q := by have := hw.1; omega
  let g := fun x => (q : AC)^k * skipZero (f x)
  have hstable : StableInt (∏ i, g (z i)) := by
    apply stable_product hw
    · intro i
      by_cases h : f (z i) = 0
      · simpa [g, skipZero, h] using (int_nat q).pow k
      · simpa [g, skipZero, h] using hi i
    · intro σ x
      simp only [g, map_mul, map_pow, map_natCast, skipZero_map, hg]
  have hn (i : Fin b) : g (z i) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne')) (skipZero_ne _)
  have hlog := log_nonneg (norm_of_stableInt hstable (prod_ne_zero_iff.mpr (fun i _ => hn i)))
  rw [map_prod, norm_prod, Real.log_prod _ _ (fun i _ =>
    norm_ne_zero_iff.mpr ((map_ne_zero_iff incl incl.injective).mpr (hn i)))] at hlog
  apply joint_loss _ ht hb
  convert hlog using 1
  refine sum_congr rfl fun i _ => ?_
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq
  have hs : ‖incl (skipZero (f (z i)))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero_iff incl incl.injective).mpr (skipZero_ne _))
  simp only [g, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast,
    Real.log_mul (pow_ne_zero k hp.ne') hs, Real.log_pow, skipZero_log]

def single (x : ℂ) (n : ℕ) := loss ‖1 - x^n‖

def total (z : Fin b → AC) (n : ℕ) := ∑ i, single (incl (z i)) n

lemma single_nonneg (x : ℂ) (n : ℕ) : 0 ≤ single x n := loss_nonneg _

lemma total_nonneg (z : Fin b → AC) (n : ℕ) : 0 ≤ total z n :=
  sum_nonneg fun _ _ => single_nonneg _ _

lemma log_norm_upper {x : ℂ} {T : ℝ} (ht : 1 ≤ T) (hx : ‖x‖ ≤ T) :
    log ‖x‖ ≤ log T := by
  by_cases h : x = 0
  · simpa [h] using log_nonneg ht
  · exact log_le_log (norm_pos_iff.mpr h) hx

lemma chord_bound {x : ℂ} (hx : ‖x‖ = 1) (n : ℕ) : ‖1 - x^n‖ ≤ 2 := by
  exact (norm_sub_le _ _).trans (by simp [norm_pow, hx]; norm_num)

theorem integer_evaluation (hw : Weil q z) (h : ℕ) :
    total z h ≤ b * h * log q + b * log 2 := by
  have e := joint_evaluation hw (fun x => 1 - x^h) h
    (T := log 2) (fun i => by
      rw [mul_sub, mul_one, ← mul_pow]
      exact ((int_nat q).pow h).sub ((hw.integral i).pow h))
    (fun σ x => by simp) (log_nonneg (by norm_num)) fun i => by
      simp only [map_sub, map_one, map_pow]
      exact log_norm_upper (by norm_num) (chord_bound (hw.2.1 i) h)
  simp only [map_sub, map_one, map_pow] at e
  unfold total single
  exact e.trans (by linarith)

end Fluct
