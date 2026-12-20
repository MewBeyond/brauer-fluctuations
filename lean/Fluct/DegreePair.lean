import Fluct.Components
import Fluct.RealGram

open Module

noncomputable section
namespace Fluct

lemma integral_pair_exists {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (B : RealPair M N) (h : ∀ x y, ∃ z : ℤ, (z:ℝ) = B x y) :
    ∃ P : Pair M N, ∀ x y, (P x y:ℝ) = B x y := by
  choose p hp using h
  let v (x : M) : N →ₗ[ℤ] ℤ :=
    { toFun := p x
      map_add' := fun y z => Int.cast_injective (α := ℝ) (by rw [Int.cast_add, hp, hp, hp, map_add])
      map_smul' := fun r y => Int.cast_injective (α := ℝ) (by
        simp only [RingHom.id_apply, smul_eq_mul,Int.cast_mul,hp,map_zsmul,zsmul_eq_mul]) }
  have h1 (x y : M) : v (x+y) = v x + v y := by
    apply LinearMap.ext
    intro z
    change p (x+y) z = p x z + p y z
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_add,hp,hp,hp,map_add, LinearMap.add_apply]
  have h2 (r : ℤ) (x : M) : v (r • x) = r • v x := by
    apply LinearMap.ext
    intro z
    change p (r • x) z = r • p x z
    apply Int.cast_injective (α := ℝ)
    rw [smul_eq_mul,Int.cast_mul,hp,hp,map_zsmul,LinearMap.smul_apply,zsmul_eq_mul]
  exact ⟨{ toFun := v, map_add' := h1, map_smul' := h2 },hp⟩

variable {X Y : Tower}

structure HeightInputs (T : Fibres X) (B : RealPair X.lattice Y.lattice) : Prop where
  invariant : ∀ x y, B (X.F x) (Y.F y) = B x y
  left : ∀ x, (∀ y, B x y = 0) → x = 0
  right : ∀ y, (∀ x, B x y = 0) → y = 0
  degrees : ∀ a : X.points, T.δ a = 0 → ∀ y, ∃ m : ℤ, (m:ℝ) = B (X.geom.π a) y

variable {T : Fibres X} {B : RealPair X.lattice Y.lattice}

def Realizes (T : Fibres X) (B : RealPair X.lattice Y.lattice)
    (P : Pair T.identityLattice Y.lattice) : Prop :=
  ∀ x y, (P x y:ℝ) = B x y

lemma HeightInputs.lift (h : HeightInputs T B) :
    ∃ P : Pair T.identityLattice Y.lattice, Realizes T B P := by
  apply integral_pair_exists (realPull B T.identityLattice.subtype LinearMap.id)
  intro x y
  obtain ⟨a,ha,he⟩ := T.mem_identity.mp x.property
  change ∃ m : ℤ, (m:ℝ) = B (x:X.lattice) y
  rw [← he]
  exact h.degrees _ ha _

theorem HeightInputs.good (h : HeightInputs T B) {P : Pair T.identityLattice Y.lattice}
    (he : Realizes T B P) (hx : Periodic X.F) (hy : Periodic Y.F) :
    GoodPair P T.action Y.F := by
  refine ⟨⟨?_,?_⟩,?_,T.periodic hx,hy⟩
  · intro x ht
    apply Subtype.ext
    apply h.left
    intro y
    rw [← he, ht, Int.cast_zero]
  · intro y ht
    apply h.right
    intro x
    obtain ⟨n,hn,hp⟩ := T.full.covers
    obtain ⟨u,hu⟩ := hp x
    have hz : B u y = 0 := by rw [← he,ht,Int.cast_zero]
    change B (T.identityLattice.subtype u) y = 0 at hz
    rw [hu,map_nsmul, LinearMap.smul_apply] at hz
    exact (nsmul_right_inj hn.ne').mp (by simpa using hz)
  · intro x y
    apply Int.cast_injective (α := ℝ)
    rw [he,he]
    exact h.invariant _ _

end Fluct
