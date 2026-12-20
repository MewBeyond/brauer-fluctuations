import Fluct.Orbit

open Finset Module ArithmeticFunction

noncomputable section
namespace Fluct

variable {M : Type*} [AddCommGroup M] {F : End ℤ M} {n s t h : ℕ} {x : M}

lemma divisor_unique {f g : ℕ → M} (he : ∀ m : ℕ, 0 < m →
    ∑ d ∈ m.divisors, f d = ∑ d ∈ m.divisors, g d) (hh : 0 < h) : f h = g h := by
  let u := fun m : ℕ => ∑ d ∈ m.divisors, g d
  have hf := (sum_eq_iff_sum_smul_moebius_eq (f := f) (g := u)).mp he h hh
  have hg := (sum_eq_iff_sum_smul_moebius_eq (f := g) (g := u)).mp (fun _ _ => rfl) h hh
  exact hf.symm.trans hg

def proj (F : End ℤ M) (n h : ℕ) : End ℤ M :=
  ∑ s ∈ h.divisors, moebius (h/s) • orbit F n s

def block (F : End ℤ M) (h : ℕ) : Submodule ℤ M :=
  fixed F h ⊓ ⨅ s : {s : ℕ // ¬ h ∣ s}, LinearMap.ker (orbit F h s)

lemma mem_block : x ∈ block F h ↔
    x ∈ fixed F h ∧ ∀ s : ℕ, ¬ h ∣ s → orbit F h s x = 0 := by
  simp only [block, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]

lemma block_le : block F h ≤ fixed F h := inf_le_left

lemma proj_sum (F : End ℤ M) (n : ℕ) (hh : 0 < h) :
    ∑ d ∈ h.divisors, proj F n d = orbit F n h := by
  suffices ∀ k : ℕ, 0 < k → ∑ d ∈ k.divisors, proj F n d = orbit F n k from this h hh
  rw [sum_eq_iff_sum_smul_moebius_eq]
  intro k _
  exact Nat.sum_divisorsAntidiagonal' (fun a b => moebius a • orbit F n b)

lemma proj_decompose (hn : 0 < n) (hx : x ∈ fixed F n) :
    ∑ d ∈ n.divisors, proj F n d x = n • x := by
  rw [← LinearMap.sum_apply, proj_sum F n hn, orbit_on hx]

lemma proj_fixed (hx : x ∈ fixed F n) (h : ℕ) : proj F n h x ∈ fixed F h := by
  rw [proj, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro s hs
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (fixed_mono (Nat.dvd_of_mem_divisors hs) (orbit_fixed hx s))

lemma proj_preserves (hx : x ∈ fixed F n) (m h : ℕ) : proj F m h x ∈ fixed F n := by
  rw [proj, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro s _
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (orbit_preserves hx _ _)

lemma filter_divisors (hh : 0 < h) (t : ℕ) :
    h.divisors.filter (· ∣ t) = (Nat.gcd t h).divisors := by
  have hp := Nat.gcd_pos_of_pos_right t hh
  ext j
  simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hh.ne', hp.ne', and_comm]

variable [IsAddTorsionFree M]

lemma orbit_proj (hn : 0 < n) (hx : x ∈ fixed F n) (hh : 0 < h) (t : ℕ) :
    orbit F n t (proj F n h x) = if h ∣ t then n • proj F n h x else 0 := by
  apply divisor_unique (f := fun d => orbit F n t (proj F n d x))
    (g := fun d => if d ∣ t then n • proj F n d x else 0) _ hh
  intro k hk
  rw [← map_sum, ← LinearMap.sum_apply, proj_sum F n hk, orbit_twice hn hx, ← sum_filter,
    filter_divisors hk, ← Finset.smul_sum, ← LinearMap.sum_apply,
    proj_sum F n (Nat.gcd_pos_of_pos_right t hk)]

lemma proj_range (hn : 0 < n) (hx : x ∈ fixed F n) (hh : 0 < h) :
    proj F n h x ∈ block F h := by
  have hs := proj_fixed hx h
  apply mem_block.mpr
  refine ⟨hs, fun s hd => ?_⟩
  apply (nsmul_right_inj hn.ne').mp
  rw [orbit_change (proj_preserves hx n h) hs, orbit_proj hn hx hh, if_neg hd, smul_zero, smul_zero]

lemma orbit_block (hx : x ∈ block F h) (hh : 0 < h) (hy : x ∈ fixed F n) (t : ℕ) :
    orbit F n t x = if h ∣ t then n • x else 0 := by
  split
  · rename_i hd
    exact orbit_on (fixed_mono hd (block_le hx)) _
  · rename_i hd
    apply (nsmul_right_inj hh.ne').mp
    rw [orbit_change (block_le hx) hy, (mem_block.mp hx).2 t hd, smul_zero, smul_zero]

lemma proj_block (hx : x ∈ block F h) (hh : 0 < h) (hy : x ∈ fixed F n)
    (ht : 0 < t) : proj F n t x = if h = t then n • x else 0 := by
  apply divisor_unique (f := fun d => proj F n d x)
    (g := fun d => if h = d then n • x else 0) _ ht
  intro k hk
  rw [← LinearMap.sum_apply, proj_sum F n hk, orbit_block hx hh hy]
  simp [Nat.mem_divisors, hk.ne']

lemma proj_self (hx : x ∈ block F h) (hh : 0 < h) :
    proj F h h x = h • x := by rw [proj_block hx hh (block_le hx) hh, if_pos rfl]

end Fluct
