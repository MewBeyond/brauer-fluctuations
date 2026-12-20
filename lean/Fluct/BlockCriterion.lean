import Fluct.LayerPair

open Module Finset

noncomputable section
namespace Fluct.Standard

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
  [IsAddTorsionFree M] [IsAddTorsionFree N]
  {F : End ℤ M} {G : End ℤ N} {B : Pair M N}
  {h s : ℕ} {x : M} {y : N}

def exactOrder (F : End ℤ M) (h : ℕ) (x : M) : Prop :=
  (F^h) x = x ∧ ∀ s ∈ h.divisors, s < h →
    ∑ j ∈ range (h/s), (F^(s*j)) x = 0

omit [IsAddTorsionFree M] in
lemma orbit_short (hx : x ∈ fixed F h) (hs : s ∈ h.divisors) :
    orbit F h s x = s • ∑ j ∈ range (h/s), (F^(s*j)) x := by
  rw [orbit_marked hx hs, ← sum_filter]
  have hp := Nat.pos_of_mem_divisors hs
  have he : {j ∈ range h | s ∣ j} = (range (h/s)).image (fun i => s*i) := by
    rw [← marked_powers hp (h/s), Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs)]
  rw [he,sum_image (by intro i _ j _ h; exact Nat.eq_of_mul_eq_mul_left hp h),smul_sum]

lemma block_iff (hh : 0 < h) : x ∈ block F h ↔ exactOrder F h x := by
  rw [mem_block,exactOrder,← mem_fixed]
  refine and_congr_right fun hx => ⟨fun hv s hs ht => ?_,fun hu t hd => ?_⟩
  · have he := hv s (fun e => ht.not_ge (Nat.le_of_dvd (Nat.pos_of_mem_divisors hs) e))
    rw [orbit_short hx hs] at he
    apply (nsmul_right_inj (Nat.pos_of_mem_divisors hs).ne').mp
    rwa [smul_zero]
  · have hg : Nat.gcd t h ∈ h.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hh.ne'⟩
    have ht : Nat.gcd t h < h :=
      lt_of_le_of_ne (Nat.le_of_dvd hh (Nat.gcd_dvd_right _ _))
        (fun e => hd (e ▸ Nat.gcd_dvd_left t h))
    have he := orbit_twice hh hx h t
    rw [orbit_on hx, map_nsmul, orbit_short hx hg, hu _ hg ht, smul_zero] at he
    exact (nsmul_right_inj hh.ne').mp he

omit [IsAddTorsionFree N] in
lemma proj_test (hi : Invariant B F G) (hh : 0 < h)
    (hx : x ∈ fixed F h) (hy : y ∈ block G h) :
    B (proj F h h x) y = h • B x y := by
  have he := congrArg (fun z => B z y) (proj_decompose hh hx)
  simp only [map_sum, LinearMap.sum_apply, map_nsmul, LinearMap.smul_apply] at he
  rw [sum_eq_single_of_mem h (Nat.mem_divisors_self _ hh.ne') (fun j hj hjh =>
    block_orthogonal hi (Nat.pos_of_mem_divisors hj) hh
      (proj_range hh hx (Nat.pos_of_mem_divisors hj)) hy hjh)] at he
  exact he

theorem kernel_orthogonal (hp : GoodPair B F G) (hh : 0 < h) (hx : x ∈ fixed F h) :
    proj F h h x = 0 ↔ ∀ y ∈ block G h, B x y = 0 := by
  constructor
  · intro he y hy
    have h := proj_orthogonal (B := B.flip) hp.inv.flip hh hh hy hx he
    exact h
  · intro ht
    have he := proj_range hh hx hh
    have hv (y : block G h) : B (proj F h h x) y = 0 := by
      rw [proj_test hp.inv hh hx y.property, ht y y.property, smul_zero]
    exact congrArg Subtype.val ((hp.exact hh).left ⟨_,he⟩ hv)

theorem adjoint (hi : Invariant B F G) (hh : 0 < h)
    (hx : x ∈ fixed F h) (hy : y ∈ fixed G h) :
    B (proj F h h x) y = B x (proj G h h y) := by
  have h1 := proj_test hi hh hx (proj_range hh hy hh)
  have h2 := proj_test hi.flip hh hy (proj_range hh hx hh)
  exact (nsmul_right_inj hh.ne').mp (h2.symm.trans h1)

end Fluct.Standard
