import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Polynomial Finset

noncomputable section
namespace Fluct

abbrev AC := ↥(algebraicClosure ℚ ℂ)
abbrev incl : AC →+* ℂ := algebraMap AC ℂ

def StableInt (x : AC) : Prop :=
  IsIntegral ℤ x ∧ ∀ σ : AC ≃ₐ[ℚ] AC, σ x = x

lemma stableInt_cast {x : AC} (hx : StableInt x) : ∃ m : ℤ, (m : AC) = x := by
  have h : x ∈ (⊥ : IntermediateField ℚ AC) := by
    rw [← InfiniteGalois.fixedField_bot, IntermediateField.mem_fixedField_iff]
    exact fun σ _ => hx.2 σ
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp h
  have hi : IsIntegral ℤ y := (isIntegral_algebraMap_iff
    (algebraMap ℚ AC).injective).mp (hy.symm ▸ hx.1)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ⟨m, by rw [← hy, ← hm]; simp⟩

lemma norm_of_stableInt {x : AC} (hx : StableInt x) (hne : x ≠ 0) : 1 ≤ ‖incl x‖ := by
  obtain ⟨m, rfl⟩ := stableInt_cast hx
  have hm : m ≠ 0 := by intro h; simp [h] at hne
  rw [map_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hm

lemma prod_of_factors {b : ℕ} {P : ℤ[X]} {β : Fin b → AC}
    (h : P.map (algebraMap ℤ AC) = ∏ i, (X - C (β i))) :
    (P.map (algebraMap ℤ AC)).roots = univ.val.map β := by
  rw [h, ← roots_multiset_prod_X_sub_C (univ.val.map β), Multiset.map_map]
  rfl

lemma integral_of_factor {b : ℕ} {P : ℤ[X]} {β : Fin b → AC}
    (hm : P.Monic) (h : P.map (algebraMap ℤ AC) = ∏ i, (X - C (β i)))
    (i : Fin b) : IsIntegral ℤ (β i) := by
  refine ⟨P, hm, ?_⟩
  rw [← Polynomial.eval_map, ← IsRoot.def, ← mem_roots (hm.map _).ne_zero,
    prod_of_factors h]
  exact Multiset.mem_map.mpr ⟨i, mem_univ_val i, rfl⟩

lemma galois_factors {b : ℕ} {P : ℤ[X]} {β : Fin b → AC}
    (h : P.map (algebraMap ℤ AC) = ∏ i, (X - C (β i))) (σ : AC ≃ₐ[ℚ] AC) :
    univ.val.map (fun i => σ (β i)) = univ.val.map β := by
  apply Eq.trans _ (prod_of_factors h)
  symm
  apply prod_of_factors
  have he : (σ.toRingEquiv.toRingHom).comp (algebraMap ℤ AC) = algebraMap ℤ AC :=
    Subsingleton.elim _ _
  rw [← he, ← Polynomial.map_map, h, Polynomial.map_prod]
  simp

/-- Integral characteristic polynomial, with the reciprocal roots written as q z. -/
def Weil {b : ℕ} (q : ℕ) (z : Fin b → AC) : Prop :=
  2 ≤ q ∧ (∀ i, ‖incl (z i)‖ = 1) ∧
  ∃ P : ℤ[X], P.Monic ∧ P.natDegree = b ∧
    P.map (algebraMap ℤ AC) = ∏ i, (X - C (q * z i))

variable {b q : ℕ} {z : Fin b → AC}

lemma Weil.integral (hw : Weil q z) (i : Fin b) : IsIntegral ℤ (q * z i) := by
  obtain ⟨P, hm, _, h⟩ := hw.2.2
  exact integral_of_factor (β := fun i => q * z i) hm h i

lemma Weil.stable (hw : Weil q z) (σ : AC ≃ₐ[ℚ] AC) :
    univ.val.map (fun i => σ (z i)) = univ.val.map z := by
  obtain ⟨P, _, _, h⟩ := hw.2.2
  have hq : (q : AC) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hw.1; omega)
  have he := congrArg (Multiset.map (fun x : AC => x / q))
    (galois_factors (β := fun i => q * z i) h σ)
  simpa only [Multiset.map_map, Function.comp_def, map_mul, map_natCast,
    mul_div_cancel_left₀ _ hq] using he

lemma stable_product (hw : Weil q z) (f : AC → AC)
    (hi : ∀ i, IsIntegral ℤ (f (z i)))
    (hf : ∀ (σ : AC ≃ₐ[ℚ] AC) (x : AC), σ (f x) = f (σ x)) :
    StableInt (∏ i, f (z i)) := by
  refine ⟨IsIntegral.prod _ (fun i _ => hi i), fun σ => ?_⟩
  rw [map_prod]
  simp only [hf]
  have he := congrArg (fun m : Multiset AC => (m.map f).prod) (hw.stable σ)
  simp only [Multiset.map_map, Function.comp_def] at he
  exact he

end Fluct
