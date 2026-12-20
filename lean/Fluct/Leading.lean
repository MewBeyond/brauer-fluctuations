import Fluct.FixedRank
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

open Finset Real Filter Topology
open scoped Classical

noncomputable section
namespace Fluct

def central (q n : ℕ) (s : ℝ) := (q:ℝ)^((n:ℝ)*(1-s))

def localNorm (w : ℂ) (t : ℝ) := ‖1 - w * (t:ℂ)‖

def numerator {b : ℕ} (q : ℕ) (z : Fin b → AC) (n : ℕ) (s : ℝ) :=
  ∏ i, localNorm (incl (z i)^n) (central q n s)

variable {q n b : ℕ}

lemma central_one (q n : ℕ) : central q n 1 = 1 := by simp [central]

lemma central_derivative (hq : 2 ≤ q) (n : ℕ) :
    HasDerivAt (central q n) (-(n*log q)) 1 := by
  have h := ((((hasDerivAt_id' (1:ℝ)).const_sub 1).const_mul (n:ℝ)).const_mul (log q)).exp
  unfold central
  simp only [Real.rpow_def_of_pos (qpos hq)]
  convert h using 1
  simp
  ring

lemma central_limit (hq : 2 ≤ q) (n : ℕ) :
    Tendsto (central q n) (𝓝[≠] (1:ℝ)) (𝓝 1) := by
  have h := (central_derivative hq n).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {(1:ℝ)}ᶜ))
  rwa [central_one] at h

lemma simple_zero (hq : 2 ≤ q) (hn : 0 < n) :
    Tendsto (fun s => |1 - central q n s| / |s-1|) (𝓝[≠] (1:ℝ)) (𝓝 (n * log q)) := by
  have h := (hasDerivAt_iff_tendsto_slope.mp ((central_derivative hq n).const_sub 1)).abs
  have he : 0 < n*log q := mul_pos (Nat.cast_pos.mpr hn) (log_q_pos hq)
  simpa only [slope_def_field,central_one,sub_self,sub_zero,neg_neg,abs_div,abs_of_pos he] using h

lemma local_limit (w : ℂ) {f : ℝ → ℝ} {t : ℝ}
    (h : Tendsto f (𝓝[≠] (1:ℝ)) (𝓝 t)) :
    Tendsto (fun s => localNorm w (f s)) (𝓝[≠] (1:ℝ)) (𝓝 (localNorm w t)) :=
  (tendsto_const_nhds.sub (h.ofReal.const_mul w)).norm

lemma factor_limit (hq : 2 ≤ q) (hn : 0 < n) (w : ℂ) :
    Tendsto (fun s => localNorm w (central q n s) / (if w = 1 then |s-1| else 1))
      (𝓝[≠] (1:ℝ)) (𝓝 ((if w = 1 then n * log q else 1) * skipNorm (1-w))) := by
  by_cases he : w = 1
  · subst w
    have h (t : ℝ) : localNorm 1 t = |1-t| := by
      rw [localNorm, one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    simpa [h,skipNorm] using simple_zero hq hn
  · simpa [he,skipNorm,sub_eq_zero,Ne.symm he,localNorm] using
      local_limit w (central_limit hq n)

theorem numerator_limit (hq : 2 ≤ q) (hn : 0 < n) (z : Fin b → AC) :
    Tendsto (fun s => numerator q z n s / |s-1|^multiplicity z n)
      (𝓝[≠] (1:ℝ)) (𝓝 ((n * log q)^multiplicity z n * special z n)) := by
  have h := tendsto_finset_prod univ (fun i _ => factor_limit hq hn (incl (z i)^n))
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Finset.prod_filter,
    Finset.prod_const] at h
  rw [mul_pow]
  exact h

end Fluct
