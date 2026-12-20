import Fluct.TorsionExample
import Mathlib.Topology.Instances.AddCircle.Defs

open Module

noncomputable section
namespace Fluct.Example

abbrev Circle := AddCircle (1 : ℚ)

def oddPart : AddSubgroup Circle where
  carrier := {x | ∃ d : ℕ, Odd d ∧ d • x = 0}
  zero_mem' := ⟨1,odd_one,smul_zero _⟩
  add_mem' := by
    rintro x y ⟨d,hd,hx⟩ ⟨e,he,hy⟩
    exact ⟨d*e,hd.mul he,by rw [smul_add,mul_smul d e x,mul_smul d e y,smul_comm d e x,hx,hy,
      smul_zero,smul_zero,add_zero]⟩
  neg_mem' := by
    rintro x ⟨d,hd,hx⟩
    exact ⟨d,hd,by rw [smul_neg,hx,neg_zero]⟩

abbrev OddPart := ↥oddPart
abbrev Constant := OddPart × OddPart

lemma odd_pos {d : ℕ} (hd : Odd d) : 0 < d := by
  obtain ⟨k,hk⟩ := hd
  omega

lemma odd_surjective {d : ℕ} (hd : Odd d) (x : OddPart) : ∃ y : OddPart, d • y = x := by
  let y := DivisibleBy.div x.val (d:ℤ)
  have h : d • y = x.val := by
    rw [← natCast_zsmul]
    exact DivisibleBy.div_cancel _ (Int.ofNat_ne_zero.mpr (odd_pos hd).ne')
  obtain ⟨e,he,hx⟩ := x.property
  have hy : y ∈ oddPart := ⟨e*d,he.mul hd,by rw [mul_smul,h,hx]⟩
  exact ⟨⟨y,hy⟩,Subtype.ext h⟩

def torsionParam {d : ℕ} (hd : Odd d) (i : Fin d) : OddPart :=
  ⟨i.val • ((1 / (d:ℚ):ℚ) : Circle),d,hd,by
    have he := AddCircle.addOrderOf_period_div (p := (1:ℚ)) (odd_pos hd)
    have hu := addOrderOf_dvd_iff_nsmul_eq_zero.mp he.dvd
    rw [smul_comm,hu,smul_zero]⟩

lemma torsionParam_bij {d : ℕ} (hd : Odd d) :
    Function.Injective (torsionParam hd) ∧
    ∀ x : OddPart, d • x = 0 ↔ ∃ i : Fin d, torsionParam hd i = x := by
  have hp := odd_pos hd
  have h := AddCircle.addOrderOf_period_div (p := (1:ℚ)) hp
  constructor
  · intro i j he
    apply Fin.ext
    apply nsmul_injOn_Iio_addOrderOf (x := (((1:ℚ)/(d:ℚ)):Circle))
    · rw [Set.mem_Iio,h]; exact i.isLt
    · rw [Set.mem_Iio,h]; exact j.isLt
    exact congrArg Subtype.val he
  intro x
  constructor
  · intro hx
    have hu : d • x.val = 0 := congrArg Subtype.val hx
    obtain ⟨m,hm,he⟩ := (AddCircle.nsmul_eq_zero_iff hp).mp hu
    rw [AddCircle.natCast_div_mul_eq_nsmul] at he
    exact ⟨⟨m,hm⟩,Subtype.ext he⟩
  rintro ⟨i,rfl⟩
  apply Subtype.ext
  change d • (i.val • (((1:ℚ)/(d:ℚ)):Circle)) = 0
  rw [smul_comm,addOrderOf_dvd_iff_nsmul_eq_zero.mp h.dvd,smul_zero]

abbrev double : End ℤ Constant := 2

lemma difference_double (n : ℕ) (x : Constant) :
    (double^n-1) x = (2^n-1 : ℕ) • x := by
  have ht : (1:ℕ) ≤ 2^n := Nat.one_le_two_pow
  rw [← Module.End.natCast_apply (R := ℤ),Nat.cast_sub ht,Nat.cast_pow,Nat.cast_one,
    Nat.cast_ofNat]

lemma odd_difference {n : ℕ} (hn : 0 < n) : Odd (2^n-1:ℕ) := by
  have he := Nat.even_pow.mpr ⟨even_two,hn.ne'⟩
  rw [Nat.even_iff] at he
  have ht : (1:ℕ) ≤ 2^n := Nat.one_le_two_pow
  rw [Nat.odd_iff]
  omega

lemma constant_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective ((double ^ n - 1 : End ℤ Constant)) := by
  rintro ⟨x,y⟩
  obtain ⟨a,ha⟩ := odd_surjective (odd_difference hn) x
  obtain ⟨b,hb⟩ := odd_surjective (odd_difference hn) y
  exact ⟨(a,b),by rw [difference_double]; exact Prod.ext ha hb⟩

theorem constant_card {n : ℕ} (hn : 0 < n) :
    Nat.card (fixed double n) = (2^n - 1)^2 := by
  have ho := odd_difference hn
  obtain ⟨hi,hs⟩ := torsionParam_bij ho
  let d := 2^n-1
  let f : Fin d × Fin d → fixed double n := fun i =>
    ⟨(torsionParam ho i.1,torsionParam ho i.2),LinearMap.mem_ker.mpr (by
      rw [difference_double]
      exact Prod.ext ((hs _).mpr ⟨_,rfl⟩) ((hs _).mpr ⟨_,rfl⟩))⟩
  have hb : Function.Bijective f := by
    constructor
    · intro i j he
      exact Prod.ext (hi (congrArg (fun x => x.val.1) he)) (hi (congrArg (fun x => x.val.2) he))
    intro x
    have hx := LinearMap.mem_ker.mp x.property
    rw [difference_double] at hx
    obtain ⟨i,h1⟩ := (hs x.val.1).mp (congrArg Prod.fst hx)
    obtain ⟨j,h2⟩ := (hs x.val.2).mp (congrArg Prod.snd hx)
    exact ⟨(i,j),Subtype.ext (Prod.ext h1 h2)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hb),Nat.card_prod,Nat.card_fin,sq]

end Fluct.Example
