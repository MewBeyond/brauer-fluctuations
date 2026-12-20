import Fluct.Projection

open Finset Module ArithmeticFunction

noncomputable section
namespace Fluct

variable {M : Type*} [AddCommGroup M] {F : End ℤ M} {s h : ℕ} {x : M}

lemma sum_periods (f : ℕ → M) (s k : ℕ) (hp : ∀ i, f (k+i) = f i) :
    ∑ j ∈ range (s*k), f j = s • ∑ i ∈ range k, f i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_mul, Nat.add_comm, sum_range_add, succ_nsmul, ← ih, add_comm]
    simp only [hp]

lemma marked_powers (hs : 0 < s) (k : ℕ) :
    (range (s*k)).filter (s ∣ ·) = (range k).image (fun i => s*i) := by
  ext j
  rw [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hj,l,rfl⟩
    exact ⟨l, mem_range.mpr (Nat.lt_of_mul_lt_mul_left hj), rfl⟩
  · rintro ⟨l,hl,rfl⟩
    exact ⟨Nat.mul_lt_mul_of_pos_left (mem_range.mp hl) hs, dvd_mul_right s _⟩

lemma orbit_marked (hx : x ∈ fixed F h) (hs : s ∈ h.divisors) :
    orbit F h s x = ∑ j ∈ range h, if s ∣ j then s • (F^j) x else 0 := by
  have hp := Nat.pos_of_mem_divisors hs
  obtain ⟨k,rfl⟩ := Nat.dvd_of_mem_divisors hs
  rw [← sum_filter, marked_powers hp, sum_image (by
    intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hp he), ← smul_sum, orbit, LinearMap.sum_apply]
  simp only [← pow_mul]
  apply sum_periods (fun i => (F^(s*i)) x)
  intro i
  rw [mul_add, add_comm, pow_add, End.mul_apply, mem_fixed.mp hx]

def ramanujan (h j : ℕ) : ℤ :=
  ∑ s ∈ (Nat.gcd h j).divisors, (s:ℤ) * moebius (h/s)

lemma ramanujan_expand (hh : 0 < h) (j : ℕ) (v : M) :
    ramanujan h j • v =
    ∑ s ∈ h.divisors, moebius (h/s) • (if s ∣ j then s • v else 0) := by
  rw [ramanujan, Nat.gcd_comm, ← filter_divisors hh, sum_smul, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  split <;> simp [mul_comm (s:ℤ), mul_smul]

theorem ramanujan_projection (hh : 0 < h) (hx : x ∈ fixed F h) :
    proj F h h x = ∑ j ∈ range h, ramanujan h j • (F^j) x := by
  simp only [proj, LinearMap.sum_apply, LinearMap.smul_apply, ramanujan_expand hh]
  rw [sum_comm (s := range h)]
  exact sum_congr rfl fun s hs => by rw [orbit_marked hx hs, Finset.smul_sum]

lemma fixed_saturated [IsAddTorsionFree M] {m : ℕ} (hm : m ≠ 0)
    (hx : m • x ∈ fixed F h) : x ∈ fixed F h := by
  rw [mem_fixed, map_nsmul] at hx
  exact mem_fixed.mpr ((nsmul_right_inj hm).mp hx)

lemma block_saturated [IsAddTorsionFree M] {m : ℕ} (hm : m ≠ 0)
    (hx : m • x ∈ block F h) : x ∈ block F h := by
  obtain ⟨hp,ht⟩ := mem_block.mp hx
  apply mem_block.mpr
  refine ⟨fixed_saturated hm hp, fun t hd => ?_⟩
  apply (nsmul_right_inj hm).mp
  rw [← map_nsmul, ht t hd, smul_zero]

end Fluct
