import Fluct.Descent

open Module

noncomputable section
namespace Fluct

variable {G M U : Type*} [AddCommGroup G] [AddCommGroup M] [AddCommGroup U]

def kernelProduct (f : G →ₗ[ℤ] M) (g : M →ₗ[ℤ] U) (hf : Function.Surjective f) :
    LinearMap.ker (g.comp f) ≃ (LinearMap.ker f × LinearMap.ker g) := by
  let s := Function.surjInv hf
  have hs : ∀ y, f (s y) = y := Function.surjInv_eq hf
  refine
    { toFun := fun x => (⟨x.val-s (f x.val),LinearMap.mem_ker.mpr (by
        rw [map_sub, hs, sub_self])⟩, ⟨f x.val, x.property⟩)
      invFun := fun y => ⟨y.1.val+s y.2.val,LinearMap.mem_ker.mpr (by
        rw [LinearMap.comp_apply, map_add, LinearMap.mem_ker.mp y.1.property, zero_add, hs,
          LinearMap.mem_ker.mp y.2.property])⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    exact Subtype.ext (sub_add_cancel _ _)
  · intro y
    apply Prod.ext <;> apply Subtype.ext <;> simp only [map_add,
      LinearMap.mem_ker.mp y.1.property, zero_add, hs, add_sub_cancel_right]

namespace Equivariant

variable {F : End ℤ G} {H : End ℤ M} {K : End ℤ U}
  (d : Equivariant F H) (c : Equivariant K F)

theorem count_product (n : ℕ) (hl : Function.Surjective (c.shift n)) :
    (d.comp c).torsionCount n = c.torsionCount n * d.torsionCount n := by
  exact (Nat.card_congr (kernelProduct (c.down n) (d.down n) (c.lang n hl))).trans
    (Nat.card_prod _ _)

theorem trace_image (n : ℕ) (hl : Function.Surjective (c.shift n)) :
    (d.comp c).recovered n = d.recovered n := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨c.down n x,rfl⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := c.lang n hl z
    exact ⟨x,rfl⟩

theorem trace_coindex (n : ℕ) (hl : Function.Surjective (c.shift n)) :
    (d.comp c).coindex n = d.coindex n := by
  rw [coindex_eq, trace_image d c n hl, coindex_eq]

lemma trace_full [Free ℤ M] [Finite (LinearMap.ker d.π)] (n : ℕ)
    (hl : Function.Surjective (c.shift n)) : Full ((d.comp c).inclusion n) := by
  refine ⟨((d.comp c).recovered n).subtype_injective,covers_of_idx ?_⟩
  change 0 < (d.comp c).coindex n
  rw [trace_coindex d c n hl]
  exact (d.descent n).1

end Equivariant
end Fluct
