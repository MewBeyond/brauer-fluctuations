import Fluct.Orbit
import Fluct.IndexBound
import Mathlib.Algebra.Module.Projective

open Module

noncomputable section
namespace Fluct

structure Equivariant {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    (F : End ℤ G) (H : End ℤ M) where
  π : G →ₗ[ℤ] M
  onto : Function.Surjective π
  comm : ∀ x, π (F x) = H (π x)

namespace Equivariant

variable {G M U : Type*} [AddCommGroup G] [AddCommGroup M] [AddCommGroup U]
  {F : End ℤ G} {H : End ℤ M} {K : End ℤ U}

def comp (d : Equivariant F H) (c : Equivariant K F) : Equivariant K H :=
  ⟨d.π.comp c.π, d.onto.comp c.onto, fun x => by simp only [LinearMap.comp_apply, c.comm, d.comm]⟩

variable (d : Equivariant F H)

lemma powers (n : ℕ) (x : G) : d.π ((F^n) x) = (H^n) (d.π x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', End.mul_apply, d.comm, ih, pow_succ', End.mul_apply]

lemma difference (n : ℕ) (x : G) :
    d.π ((F^n - 1) x) = (H^n - 1) (d.π x) := by
  simp only [LinearMap.sub_apply, End.one_apply, map_sub, d.powers]

lemma maps (n : ℕ) : ∀ x ∈ fixed F n, d.π x ∈ fixed H n := by
  intro x hx
  rw [mem_fixed, ← d.powers, mem_fixed.mp hx]

def down (n : ℕ) : fixed F n →ₗ[ℤ] fixed H n := d.π.restrict (d.maps n)

def shift (n : ℕ) : End ℤ (LinearMap.ker d.π) :=
  (F^n - 1 : End ℤ G).restrict (by
    intro x hx
    rw [LinearMap.mem_ker, d.difference, LinearMap.mem_ker.mp hx, map_zero])

def recovered (n : ℕ) := LinearMap.range (d.down n)
def inclusion (n : ℕ) := (d.recovered n).subtype
def coindex (n : ℕ) := idx (d.inclusion n)
def torsionCount (n : ℕ) := Nat.card (LinearMap.ker (d.down n))
def kernelSize := Nat.card (LinearMap.ker d.π)

lemma coindex_eq (n : ℕ) : d.coindex n = (d.recovered n).toAddSubgroup.index := by
  rw [coindex, inclusion, idx, Submodule.range_subtype]

def kernelSwap (n : ℕ) : LinearMap.ker (d.down n) ≃ LinearMap.ker (d.shift n) where
  toFun x := ⟨⟨x.val.val, congrArg Subtype.val (LinearMap.mem_ker.mp x.property)⟩,
    LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp x.val.property))⟩
  invFun y := ⟨⟨y.val.val, LinearMap.mem_ker.mpr
    (congrArg Subtype.val (LinearMap.mem_ker.mp y.property))⟩,
    LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp y.val.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma torsion_eq (n : ℕ) :
    d.torsionCount n = Nat.card (LinearMap.ker (d.shift n)) :=
  Nat.card_congr (d.kernelSwap n)

lemma torsion_le (n : ℕ) [Finite (LinearMap.ker d.π)] :
    d.torsionCount n ≤ d.kernelSize := by
  rw [d.torsion_eq]
  exact Nat.card_le_card_of_injective _ (LinearMap.ker (d.shift n)).subtype_injective

lemma adjust {n : ℕ} {y : fixed H n} {x : G} (he : d.π x = y)
    (u : LinearMap.ker d.π) (hu : ↑(d.shift n u) = (F^n-1) x) :
    y ∈ d.recovered n := by
  have hv : x-u ∈ fixed F n := by
    rw [fixed, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact hu.symm
  exact ⟨⟨x-u,hv⟩, Subtype.ext (show d.π (x-u) = y by
    rw [map_sub, LinearMap.mem_ker.mp u.property, sub_zero, he])⟩

lemma lift_difference {n : ℕ} {y : fixed H n} {x : G} (he : d.π x = y) :
    (F^n-1) x ∈ LinearMap.ker d.π := by
  rw [LinearMap.mem_ker, d.difference, he]
  exact LinearMap.mem_ker.mp y.property

lemma lang (n : ℕ) (hs : Function.Surjective (d.shift n)) : Function.Surjective (d.down n) := by
  intro y
  obtain ⟨x,he⟩ := d.onto y
  obtain ⟨u,hu⟩ := hs ⟨_,d.lift_difference (y := y) he⟩
  exact d.adjust he u (congrArg Subtype.val hu)

end Equivariant
end Fluct
