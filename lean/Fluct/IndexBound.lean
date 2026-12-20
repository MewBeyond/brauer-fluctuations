import Fluct.Index
import Mathlib.LinearAlgebra.FreeModule.ModN

open Module

noncomputable section
namespace Fluct

variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

lemma index_target [Finite P] {H : AddSubgroup N} (g : N →+ P) (h : g.ker ≤ H) :
    0 < H.index ∧ H.index ≤ Nat.card P := by
  have hd := AddSubgroup.index_dvd_of_le h
  rw [AddSubgroup.index_ker] at hd
  have hp : 0 < Nat.card g.range := Nat.card_pos
  exact ⟨Nat.pos_of_dvd_of_pos hd hp, (Nat.le_of_dvd hp hd).trans
    (Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun x => x ∈ g.range)))⟩

lemma index_mod {k : ℕ} (hk : 0 < k) [Free ℤ P] [Module.Finite ℤ P]
    (f : M →ₗ[ℤ] N) (p : N →ₗ[ℤ] P)
    (hr : ∀ x y, p x = k • y → x ∈ LinearMap.range f) :
    idx f ≤ k ^ finrank ℤ P := by
  haveI : NeZero k := ⟨hk.ne'⟩
  rw [← ModN.natCard_eq]
  apply (index_target (H := (LinearMap.range f).toAddSubgroup)
    ((ModN.mkQ k).comp p.toAddMonoidHom) ?_).2
  intro x hx
  have ht : (ModN.mkQ k) (p x) = 0 := hx
  change (LinearMap.range (LinearMap.lsmul ℤ P k)).mkQ (p x) = 0 at ht
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at ht
  obtain ⟨y,hy⟩ := ht
  apply hr x y
  simpa using hy.symm

lemma index_finite [Finite P] {f : M →ₗ[ℤ] N} (g : N →+ P)
    (hr : ∀ x, g x = 0 → x ∈ LinearMap.range f) :
    0 < idx f ∧ idx f ≤ Nat.card P :=
  index_target g (fun x hx => hr x hx)

lemma index_nsmul (H : AddSubgroup N) (x : N) : H.index • x ∈ H := by
  let u := QuotientAddGroup.mk' H
  have he : H.index • u x = 0 := by
    rw [AddSubgroup.index_eq_card]
    exact card_nsmul_eq_zero'
  rw [← map_nsmul] at he
  exact (QuotientAddGroup.eq_zero_iff _).mp he

lemma covers_of_idx {f : M →ₗ[ℤ] N} (hp : 0 < idx f) : Covers f :=
  ⟨idx f,hp,index_nsmul (LinearMap.range f).toAddSubgroup⟩

end Fluct
