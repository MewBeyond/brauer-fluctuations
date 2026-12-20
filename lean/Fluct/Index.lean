import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dual.Basis

open Module

noncomputable section
namespace Fluct

variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

def idx (f : M →ₗ[ℤ] N) : ℕ := (LinearMap.range f).toAddSubgroup.index

def Covers (f : M →ₗ[ℤ] N) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ y, k • y ∈ LinearMap.range f

structure Full (f : M →ₗ[ℤ] N) : Prop where
  inj : Function.Injective f
  covers : Covers f

lemma idx_comp {g : N →ₗ[ℤ] P} (hg : Function.Injective g) (f : M →ₗ[ℤ] N) :
    idx (g.comp f) = idx f * idx g := by
  unfold idx
  rw [LinearMap.range_comp]
  exact (LinearMap.range f).toAddSubgroup.index_map_of_injective (f := g.toAddMonoidHom) hg

lemma idx_det {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ M)
    (c : Basis ι ℤ N) {f : M →ₗ[ℤ] N} (hf : Function.Injective f) :
    idx f = (c.det (f ∘ b)).natAbs := by
  let hb := b.map (LinearEquiv.ofInjective f hf)
  haveI : Free ℤ N := Free.of_basis c
  haveI : Module.Finite ℤ N := Module.Finite.of_basis c
  have e : (LinearMap.range f).subtype ∘ hb = f ∘ b := by
    funext i
    rw [Function.comp_apply, show hb = _ from rfl, Basis.map_apply]
    rfl
  rw [← e]
  exact (Submodule.natAbs_det_basis_change c _ hb).symm

lemma idx_pos_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ M)
    (c : Basis ι ℤ N) {f : M →ₗ[ℤ] N} (hf : Function.Injective f) : 0 < idx f := by
  haveI : Free ℤ N := Free.of_basis c
  haveI : Module.Finite ℤ N := Module.Finite.of_basis c
  rw [idx_det b c hf, Basis.det_comp_basis, Int.natAbs_pos]
  intro hz
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz) (LinearMap.ker_eq_bot.mpr
    (hf.comp (c.equiv b (Equiv.refl ι)).injective))

lemma rank_le_of_cover [IsAddTorsionFree N] [Module.Finite ℤ M]
    {f : M →ₗ[ℤ] N} (hf : Covers f) (hi : Function.Injective f) :
    finrank ℤ N ≤ finrank ℤ M := by
  obtain ⟨k,hk,he⟩ := hf
  let u : N →ₗ[ℤ] N := k • LinearMap.id
  let v : N →ₗ[ℤ] (LinearMap.range f) := u.codRestrict _ he
  have hv : Function.Injective v := by
    intro x y h
    exact (nsmul_right_inj hk.ne').mp (congrArg Subtype.val h)
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (LinearEquiv.ofInjective f hi).symm.toLinearMap.comp v)
      ((LinearEquiv.ofInjective f hi).symm.injective.comp hv)

variable [Free ℤ M] [Module.Finite ℤ M] [Free ℤ N] [Module.Finite ℤ N]

omit [Free ℤ M] [Module.Finite ℤ M] in
lemma bases_of_rank (he : finrank ℤ M = finrank ℤ N) :
    Nonempty (Basis (Fin (finrank ℤ M)) ℤ N) :=
  ⟨(finBasis ℤ N).reindex (finCongr he.symm)⟩

omit [Free ℤ M] [Free ℤ N] in
lemma Full.rank [IsAddTorsionFree N] {f : M →ₗ[ℤ] N} (hf : Full f) :
    finrank ℤ M = finrank ℤ N :=
  le_antisymm (LinearMap.finrank_le_finrank_of_injective hf.inj)
    (rank_le_of_cover hf.covers hf.inj)

lemma Full.pos [IsAddTorsionFree N] {f : M →ₗ[ℤ] N} (hf : Full f) : 0 < idx f := by
  obtain ⟨c⟩ := bases_of_rank hf.rank
  exact idx_pos_basis (finBasis ℤ M) c hf.inj

end Fluct
