import Fluct.Quotient

open Module

noncomputable section
namespace Fluct.Equivariant

variable {G M : Type*} [AddCommGroup G] [AddCommGroup M]
  {F : End ℤ G} {H : End ℤ M} (d : Equivariant F H)

lemma kernel_torsion [IsAddTorsionFree M] {A : Type*} [AddCommGroup A] (p : A →ₗ[ℤ] M)
    [Finite (LinearMap.ker p)] (x : A) :
    x ∈ LinearMap.ker p ↔ ∃ m : ℕ, 0 < m ∧ m • x = 0 := by
  constructor
  · intro hx
    exact ⟨Nat.card (LinearMap.ker p), Nat.card_pos,
      congrArg (fun y : LinearMap.ker p => (y:A)) (card_nsmul_eq_zero' (x := ⟨x,hx⟩))⟩
  rintro ⟨m,hm,he⟩
  apply LinearMap.mem_ker.mpr
  apply (nsmul_right_inj hm.ne').mp
  rw [← map_nsmul, he, map_zero, smul_zero]

lemma defect_card [Finite (LinearMap.ker d.π)] (n : ℕ) :
    Nat.card ((LinearMap.ker d.π) ⧸ (d.shift n).toAddMonoidHom.range) =
    d.torsionCount n := by
  rw [d.torsion_eq, ← AddSubgroup.index_eq_card, AddSubgroup.index_range]
  rfl

variable [Finite (LinearMap.ker d.π)] [Free ℤ M]

theorem coindex_dvd (n : ℕ) : d.coindex n ∣ d.torsionCount n := by
  obtain ⟨l,hl⟩ := Module.projective_lifting_property d.π
    (LinearMap.id (R := ℤ) (M := M)) d.onto
  have he (y : M) : d.π (l y) = y := DFunLike.congr_fun hl y
  let a : fixed H n →ₗ[ℤ] LinearMap.ker d.π :=
    ((F^n - 1 : End ℤ G).comp (l.comp (fixed H n).subtype)).codRestrict _
      (fun x => d.lift_difference (y := x) (he x))
  let g := (QuotientAddGroup.mk' (d.shift n).toAddMonoidHom.range).comp a.toAddMonoidHom
  rw [d.coindex_eq, ← d.defect_card]
  refine dvd_trans ?_ (show Nat.card g.range ∣ _ from
    ⟨g.range.index,g.range.card_mul_index.symm⟩)
  rw [← AddSubgroup.index_ker]
  apply AddSubgroup.index_dvd_of_le
  intro y hy
  have hh : a y ∈ (d.shift n).toAddMonoidHom.range :=
    (QuotientAddGroup.eq_zero_iff _).mp hy
  obtain ⟨u,hu⟩ := hh
  exact d.adjust (he y) u (congrArg Subtype.val hu)

theorem descent (n : ℕ) : 0 < d.coindex n ∧ d.coindex n ≤ d.torsionCount n := by
  have hp : 0 < d.torsionCount n := by rw [d.torsion_eq]; exact Nat.card_pos
  exact ⟨Nat.pos_of_dvd_of_pos (d.coindex_dvd n) hp,Nat.le_of_dvd hp (d.coindex_dvd n)⟩

lemma full (n : ℕ) : Full (d.inclusion n) :=
  ⟨(d.recovered n).subtype_injective,covers_of_idx (d.descent n).1⟩

lemma count_pos (n : ℕ) : 0 < d.torsionCount n := (d.descent n).1.trans_le (d.descent n).2

end Fluct.Equivariant
