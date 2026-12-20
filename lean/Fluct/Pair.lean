import Fluct.Index

open Module

noncomputable section
namespace Fluct

abbrev Pair (M N : Type*) [AddCommGroup M] [AddCommGroup N] := M →ₗ[ℤ] N →ₗ[ℤ] ℤ

variable {M N P Q : Type*} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup P] [AddCommGroup Q]

structure Nondeg (B : Pair M N) : Prop where
  left : ∀ x, (∀ y, B x y = 0) → x = 0
  right : ∀ y, (∀ x, B x y = 0) → y = 0

variable {B : Pair M N}

def disc (B : Pair M N) : ℕ := idx B

def pull (B : Pair M N) (f : P →ₗ[ℤ] M) (g : Q →ₗ[ℤ] N) : Pair P Q :=
  (((B.comp f).flip).comp g).flip

lemma Nondeg.flip (h : Nondeg B) : Nondeg B.flip := ⟨h.right,h.left⟩

lemma Nondeg.inj (h : Nondeg B) : Function.Injective B := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  exact h.left x fun y => by rw [hx]; rfl

lemma Nondeg.comp {f : P →ₗ[ℤ] M} (h : Nondeg B) (hf : Full f) :
    Nondeg (B.comp f) := by
  constructor
  · intro x hx
    exact hf.inj ((h.left _ hx).trans (map_zero f).symm)
  intro y hy
  obtain ⟨m,hm,he⟩ := hf.covers
  refine h.right y fun x => ?_
  obtain ⟨z,hz⟩ := he x
  have h0 : B (f z) y = 0 := hy z
  rw [hz, map_nsmul, LinearMap.smul_apply] at h0
  exact (nsmul_right_inj hm.ne').mp (by simpa using h0)

lemma Nondeg.pull {f : P →ₗ[ℤ] M} {g : Q →ₗ[ℤ] N} (h : Nondeg B)
    (hf : Full f) (hg : Full g) : Nondeg (Fluct.pull B f g) :=
  ((h.comp hf).flip.comp hg).flip

def gram {ι : Type*} (B : Pair M N) (b : ι → M) (c : ι → N) : Matrix ι ι ℤ :=
  Matrix.of fun i j => B (b i) (c j)

theorem disc_matrix (h : Nondeg B) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ M) (c : Basis ι ℤ N) :
    disc B = (gram B b c).det.natAbs := by
  rw [disc, idx_det b c.dualBasis h.inj, Basis.det_apply]
  have he : c.dualBasis.toMatrix (B ∘ b) = (gram B b c).transpose := by
    ext i j
    rw [Basis.toMatrix_apply]
    exact c.dualBasis_equivFun (B (b j)) i
  rw [he, Matrix.det_transpose]

lemma Nondeg.rank_le [Free ℤ N] [Module.Finite ℤ N] (h : Nondeg B) :
    finrank ℤ M ≤ finrank ℤ N := by
  let b := finBasis ℤ N
  haveI : Module.Finite ℤ (N →ₗ[ℤ] ℤ) := Module.Finite.of_basis b.dualBasis
  exact (LinearMap.finrank_le_finrank_of_injective h.inj).trans
    ((finrank_eq_card_basis b.dualBasis).trans (finrank_eq_card_basis b).symm).le

variable [Free ℤ M] [Module.Finite ℤ M] [Free ℤ N] [Module.Finite ℤ N]

lemma Nondeg.rank (h : Nondeg B) : finrank ℤ M = finrank ℤ N :=
  le_antisymm h.rank_le h.flip.rank_le

lemma disc_pos (h : Nondeg B) : 0 < disc B := by
  obtain ⟨c⟩ := bases_of_rank h.rank
  exact idx_pos_basis (finBasis ℤ M) c.dualBasis h.inj

lemma disc_flip (h : Nondeg B) : disc B.flip = disc B := by
  obtain ⟨c⟩ := bases_of_rank h.rank
  let b := finBasis ℤ M
  rw [disc_matrix h.flip c b, disc_matrix h b c]
  exact congrArg Int.natAbs (Matrix.det_transpose (gram B b c))

variable [Free ℤ P] [Module.Finite ℤ P] [Free ℤ Q] [Module.Finite ℤ Q]

omit [Free ℤ M] [Module.Finite ℤ M] in
theorem disc_pull {f : P →ₗ[ℤ] M} {g : Q →ₗ[ℤ] N} (h : Nondeg B)
    (hf : Full f) (hg : Full g) :
    disc (pull B f g) = idx f * idx g * disc B := by
  rw [pull, disc_flip ((h.comp hf).flip.comp hg), disc, idx_comp (h.comp hf).flip.inj,
    ← disc, disc_flip (h.comp hf), disc, idx_comp h.inj, disc]
  ac_rfl

end Fluct
