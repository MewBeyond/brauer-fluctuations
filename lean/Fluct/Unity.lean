import Fluct.Evaluate

open Real Finset
open scoped Classical

noncomputable section
namespace Fluct

def TorsionRoot {K : Type*} [Field K] (x : K) : Prop := ∃ n : ℕ, 0 < n ∧ x ^ n = 1

lemma torsionRoot_map {K L : Type*} [Field K] [Field L] (f : K →+* L) (x : K) :
    TorsionRoot (f x) ↔ TorsionRoot x := by
  unfold TorsionRoot
  simp only [← map_pow, map_eq_one_iff f f.injective]

def torsionFactor (n : ℕ) (x : AC) := if TorsionRoot x then 1 - x^n else 1

lemma torsionFactor_int (x : AC) (n : ℕ) : IsIntegral ℤ (torsionFactor n x) := by
  unfold torsionFactor
  split
  · rename_i ht
    obtain ⟨k, hk, hx⟩ := ht
    have hi : IsIntegral ℤ x := IsIntegral.of_pow hk (by rw [hx]; exact isIntegral_one)
    exact isIntegral_one.sub (hi.pow _)
  · exact isIntegral_one

lemma torsionFactor_map (σ : AC ≃ₐ[ℚ] AC) (x : AC) (n : ℕ) :
    σ (torsionFactor n x) = torsionFactor n (σ x) := by
  have he : TorsionRoot (σ x) ↔ TorsionRoot x := torsionRoot_map σ.toRingEquiv.toRingHom x
  by_cases ht : TorsionRoot x <;> simp [torsionFactor, he, ht]

lemma torsion_sum {b q : ℕ} {z : Fin b → AC} (hw : Weil q z) (h : ℕ) :
    ∑ i, (if TorsionRoot (incl (z i)) then single (incl (z i)) h else 0) ≤ b * log 2 := by
  have e := joint_evaluation hw (torsionFactor h) 0 (T := log 2)
    (fun i => by simpa using torsionFactor_int (z i) h)
    (fun σ x => torsionFactor_map σ x h) (log_nonneg (by norm_num)) fun i => by
      apply log_norm_upper (by norm_num)
      by_cases hi : TorsionRoot (z i)
      · simpa [torsionFactor, hi] using chord_bound (hw.2.1 i) h
      · simp [torsionFactor, hi]
  simp only [Nat.cast_zero, zero_mul, zero_add] at e
  convert e using 1
  refine sum_congr rfl fun i _ => ?_
  rw [torsionRoot_map]
  by_cases hi : TorsionRoot (z i) <;> simp [torsionFactor, hi, single, loss]

end Fluct
