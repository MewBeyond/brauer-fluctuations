import Fluct.Height
import Mathlib.RingTheory.Polynomial.GaussLemma

open Polynomial Real

noncomputable section
namespace Fluct.Standard

variable {x : AC} {P : ℤ[X]}

lemma abs_leading_mem (hh : P.leadingCoeff ≠ 0) (hd : P.natDegree = degQ x)
    (he : aeval x P = 0) : P.leadingCoeff.natAbs ∈ leadingSet x := by
  refine ⟨Int.natAbs_pos.mpr hh,?_⟩
  by_cases hp : 0 ≤ P.leadingCoeff
  · exact ⟨P,hd,Int.eq_natAbs_of_nonneg hp,he⟩
  · refine ⟨-P,by rwa [natDegree_neg],?_,by rw [map_neg,he,neg_zero]⟩
    rw [leadingCoeff_neg,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hp)]

theorem least_primitive (hd : P.natDegree = degQ x) (he : aeval x P = 0)
    (hp : 0 < P.leadingCoeff)
    (hmin : P.leadingCoeff = ((sInf (leadingSet x):ℕ):ℤ)) : P.IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  rintro r ⟨Q,rfl⟩
  rw [leadingCoeff_mul,leadingCoeff_C] at hp hmin
  have hr : r ≠ 0 := left_ne_zero_of_mul hp.ne'
  have hq : Q.leadingCoeff ≠ 0 := right_ne_zero_of_mul hp.ne'
  rw [natDegree_C_mul hr] at hd
  rw [map_mul,aeval_C] at he
  have hr' : algebraMap ℤ AC r ≠ 0 := by simpa using hr
  have ht := abs_leading_mem hq hd ((mul_eq_zero.mp he).resolve_left hr')
  have hu := Nat.sInf_le ht
  have h := congrArg Int.natAbs hmin
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h
  have hv : r.natAbs ≤ 1 := Nat.le_of_mul_le_mul_right
    ((h.le.trans hu).trans (Nat.one_mul _).ge) (Int.natAbs_pos.mpr hq)
  exact Int.isUnit_iff_natAbs_eq.mpr (le_antisymm hv (Int.natAbs_pos.mpr hr))

theorem primitive_height {q : ℕ} (hq : 0 < q) (hi : IsIntegral ℤ (q*x)) :
    ∃ P : ℤ[X], P.IsPrimitive ∧ 0 < P.leadingCoeff ∧ P.natDegree = degQ x ∧
      aeval x P = 0 ∧ P.map (algebraMap ℤ ℚ) =
        C (P.map (algebraMap ℤ ℚ)).leadingCoeff * minpoly ℚ x ∧
      unitHeight x = log (P.leadingCoeff:ℝ) / P.natDegree := by
  obtain ⟨hp,P,hd,he,hr⟩ := Nat.sInf_mem (s := leadingSet x) ⟨_,scale_leading hq hi⟩
  have hu : 0 < P.leadingCoeff := he.symm ▸ Int.natCast_pos.mpr hp
  refine ⟨P,least_primitive hd hr hu he,hu,hd,hr,?_,?_⟩
  · apply eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x)))
      (minpoly.dvd _ _ (by rw [aeval_map_algebraMap,hr]))
    exact natDegree_map_le.trans hd.le
  · rw [he,hd, Int.cast_natCast]
    rfl

end Fluct.Standard
