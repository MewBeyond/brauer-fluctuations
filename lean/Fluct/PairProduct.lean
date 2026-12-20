import Fluct.Pair
import Mathlib.LinearAlgebra.Matrix.Block

open Module

noncomputable section
namespace Fluct

variable {M N P Q : Type*} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup P] [AddCommGroup Q]
  {B : Pair M N} {D : Pair P Q}
  {A : Pair (M × P) (N × Q)}

def OrthSum (A : Pair (M × P) (N × Q)) (B : Pair M N) (D : Pair P Q) : Prop :=
  ∀ x u y v, A (x,u) (y,v) = B x y + D u v

lemma OrthSum.nondeg (he : OrthSum A B D) (h : Nondeg A) :
    Nondeg B ∧ Nondeg D := by
  constructor
  · constructor
    · intro x hx
      have ht : (x,(0:P)) = 0 := h.left _ fun ⟨y,v⟩ => by simp [he x 0 y v, hx]
      exact congrArg Prod.fst ht
    · intro y hy
      have ht : (y,(0:Q)) = 0 := h.right _ fun ⟨x,u⟩ => by simp [he x u y 0, hy]
      exact congrArg Prod.fst ht
  · constructor
    · intro u hu
      have ht : ((0:M),u) = 0 := h.left _ fun ⟨y,v⟩ => by simp [he 0 u y v, hu]
      exact congrArg Prod.snd ht
    · intro v hv
      have ht : ((0:N),v) = 0 := h.right _ fun ⟨x,u⟩ => by simp [he x u 0 v, hv]
      exact congrArg Prod.snd ht

lemma OrthSum.matrix (he : OrthSum A B D) {ι κ : Type*} (b : Basis ι ℤ M)
    (c : Basis ι ℤ N) (e : Basis κ ℤ P) (f : Basis κ ℤ Q) :
    gram A (b.prod e) (c.prod f) = Matrix.fromBlocks (gram B b c) 0 0 (gram D e f) := by
  ext i j
  cases i <;> cases j <;> simp [gram, Basis.prod_apply, he _ _ _ _]

variable [Free ℤ M] [Module.Finite ℤ M] [Free ℤ N] [Module.Finite ℤ N]
  [Free ℤ P] [Module.Finite ℤ P] [Free ℤ Q] [Module.Finite ℤ Q]

theorem OrthSum.factor (he : OrthSum A B D) (h : Nondeg A) :
    disc A = disc B * disc D := by
  obtain ⟨h1,h2⟩ := he.nondeg h
  obtain ⟨c⟩ := bases_of_rank h1.rank
  obtain ⟨f⟩ := bases_of_rank h2.rank
  let b := finBasis ℤ M
  let e := finBasis ℤ P
  rw [disc_matrix h (b.prod e) (c.prod f), he.matrix, Matrix.det_fromBlocks_zero₂₁,
    Int.natAbs_mul, disc_matrix h1 b c, disc_matrix h2 e f]

omit [Free ℤ M] [Module.Finite ℤ M] [Free ℤ N] [Module.Finite ℤ N] in
lemma disc_zero [Subsingleton M] [Subsingleton N] (h : Nondeg B) : disc B = 1 := by
  let b := Basis.empty M (R := ℤ) (ι := Fin 0)
  let c := Basis.empty N (R := ℤ) (ι := Fin 0)
  rw [disc_matrix h b c, Matrix.det_eq_one_of_card_eq_zero (by simp)]
  rfl

end Fluct
