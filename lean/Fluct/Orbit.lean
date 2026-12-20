import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

open Finset Module

noncomputable section
namespace Fluct

variable {M : Type*} [AddCommGroup M] {F : End ℤ M} {n s t h : ℕ} {x : M}

def fixed (F : End ℤ M) (n : ℕ) := LinearMap.ker (F^n - 1)
def orbit (F : End ℤ M) (n s : ℕ) : End ℤ M := ∑ j ∈ range n, (F^s)^j

lemma mem_fixed : x ∈ fixed F n ↔ (F^n) x = x := by
  simp [fixed, sub_eq_zero]

lemma periodic : x ∈ fixed F n ↔ Function.IsPeriodicPt F n x := by
  rw [mem_fixed, End.pow_apply]
  rfl

lemma fixed_mono (hs : s ∣ t) : fixed F s ≤ fixed F t := by
  obtain ⟨k,rfl⟩ := hs
  intro y hy
  exact periodic.mpr ((periodic.mp hy).mul_const _)

lemma fixed_gcd (hs : x ∈ fixed F s) (ht : x ∈ fixed F t) :
    x ∈ fixed F (Nat.gcd s t) :=
  periodic.mpr ((periodic.mp hs).gcd (periodic.mp ht))

lemma pow_swap (F : End ℤ M) (s t : ℕ) (x : M) :
    (F^s) ((F^t) x) = (F^t) ((F^s) x) := by
  rw [← End.mul_apply, ← End.mul_apply, ← pow_add, Nat.add_comm, pow_add]

lemma pow_orbit (F : End ℤ M) (n s t : ℕ) (x : M) :
    (F^t) (orbit F n s x) = orbit F n s ((F^t) x) := by
  simp only [orbit, LinearMap.sum_apply, map_sum, ← pow_mul]
  exact sum_congr rfl fun _ _ => pow_swap _ _ _ _

lemma orbit_comm (F : End ℤ M) (m n s t : ℕ) (x : M) :
    orbit F m t (orbit F n s x) = orbit F n s (orbit F m t x) := by
  simp only [orbit, LinearMap.sum_apply, map_sum, ← pow_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => pow_swap _ _ _ _

lemma orbit_fixed (hx : x ∈ fixed F n) (s : ℕ) : orbit F n s x ∈ fixed F s := by
  rw [fixed, LinearMap.mem_ker, orbit, ← End.mul_apply, mul_geom_sum, ← pow_mul,
    LinearMap.sub_apply, End.one_apply, sub_eq_zero]
  exact mem_fixed.mp (fixed_mono (dvd_mul_left n s) hx)

lemma orbit_preserves (hx : x ∈ fixed F h) (n s : ℕ) :
    orbit F n s x ∈ fixed F h := by
  rw [mem_fixed, pow_orbit, mem_fixed.mp hx]

lemma orbit_on (hx : x ∈ fixed F s) (n : ℕ) : orbit F n s x = n • x := by
  have he (j : ℕ) : ((F^s)^j) x = x := by
    rw [← pow_mul]
    exact mem_fixed.mp (fixed_mono (dvd_mul_right s j) hx)
  simp [orbit, LinearMap.sum_apply, he]

lemma orbit_change (hx : x ∈ fixed F n) (hy : x ∈ fixed F h) (s : ℕ) :
    n • orbit F h s x = h • orbit F n s x := by
  rw [← orbit_on (orbit_fixed hy s), orbit_comm, orbit_on (orbit_fixed hx s)]

variable [IsAddTorsionFree M]

lemma orbit_twice (hn : 0 < n) (hx : x ∈ fixed F n) (s t : ℕ) :
    orbit F n t (orbit F n s x) = n • orbit F n (Nat.gcd t s) x := by
  have ht := orbit_fixed (orbit_preserves hx n s) t
  have hs := orbit_preserves (orbit_fixed hx s) n t
  have hg := orbit_fixed hx (Nat.gcd t s)
  apply (nsmul_right_inj hn.ne').mp
  rw [← orbit_on (fixed_gcd ht hs) n, orbit_comm, orbit_comm F n n s (Nat.gcd t s),
    orbit_on (fixed_mono (Nat.gcd_dvd_right _ _) hg), map_nsmul,
    orbit_on (fixed_mono (Nat.gcd_dvd_left _ _) hg)]

end Fluct
