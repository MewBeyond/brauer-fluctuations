import Fluct.Projection
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Analysis.Complex.Polynomial.Basic

open Finset Module Polynomial

noncomputable section
namespace Fluct

variable {h : ℕ}

lemma matrix_order_rank {r : ℕ} (hr : 0 < r) (A : Matrix (Fin r) (Fin r) ℚ)
    (hh : 0 < h) (hp : A^h = 1)
    (hk : ∀ s : ℕ, ¬h ∣ s → ∑ j ∈ range h, (A^s)^j = 0) :
    h.totient ≤ r := by
  haveI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  have hi : IsIntegral ℚ A := ⟨A.charpoly, A.charpoly_monic, A.aeval_self_charpoly⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (minpoly ℚ A)
    (by rw [degree_eq_natDegree (minpoly.ne_zero hi)]; exact_mod_cast (minpoly.natDegree_pos hi).ne')
  have ev (P : ℚ[X]) (he : aeval A P = 0) : aeval z P = 0 := by
    obtain ⟨Q,rfl⟩ := minpoly.dvd ℚ A he
    rw [map_mul, hz, zero_mul]
  have he : IsPrimitiveRoot z h := by
    constructor
    · have hv := ev (X^h-1) (by simp [hp])
      simpa [sub_eq_zero] using hv
    · intro s hs
      by_contra hd
      have hv := ev (∑ j ∈ range h, (X^s)^j) (by simpa using hk s hd)
      simp [hs, hh.ne'] at hv
  have ht := natDegree_le_of_dvd (minpoly.dvd ℚ z (ev _ A.aeval_self_charpoly)) A.charpoly_monic.ne_zero
  simpa [← cyclotomic_eq_minpoly_rat he hh, natDegree_cyclotomic, Matrix.charpoly_natDegree_eq_dim]
    using ht

variable {M : Type*} [AddCommGroup M] {F : End ℤ M}

lemma block_stable (F : End ℤ M) (h : ℕ) :
    ∀ x ∈ block F h, F x ∈ block F h := by
  intro x hx
  obtain ⟨h1,h2⟩ := mem_block.mp hx
  apply mem_block.mpr
  refine ⟨?_, fun t ht => ?_⟩
  · rw [mem_fixed]
    simpa only [pow_one, mem_fixed.mp h1] using pow_swap F h 1 x
  · simpa only [pow_one, h2 t ht, map_zero] using (pow_orbit F h t 1 x).symm

def blockAction (F : End ℤ M) (h : ℕ) : End ℤ (block F h) := F.restrict (block_stable F h)

lemma block_pow (x : block F h) (m : ℕ) :
    (↑((blockAction F h ^ m) x) : M) = (F ^ m) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', End.mul_apply, pow_succ', End.mul_apply]
    exact congrArg F ih

lemma block_period (F : End ℤ M) (h : ℕ) : blockAction F h ^ h = 1 := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext ((block_pow x _).trans (mem_fixed.mp (block_le x.property)))

lemma block_sum_zero (F : End ℤ M) (h s : ℕ) (hd : ¬h ∣ s) :
    ∑ j ∈ range h, (blockAction F h ^ s)^j = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have he := (mem_block.mp x.property).2 s hd
  simp only [orbit, LinearMap.sum_apply, ← pow_mul] at he
  simpa only [LinearMap.sum_apply, Submodule.coe_sum, ← pow_mul, block_pow,
    LinearMap.zero_apply, Submodule.coe_zero] using he

variable [Free ℤ M] [Module.Finite ℤ M]

def blockRank (F : End ℤ M) (h : ℕ) := finrank ℤ (block F h)

theorem exact_rank (hh : 0 < h) (hr : 0 < blockRank F h) : h.totient ≤ blockRank F h := by
  let E := LinearMap.toMatrixAlgEquiv (finBasis ℤ (block F h))
  let P := (algebraMap ℤ ℚ).mapMatrix (m := Fin (blockRank F h))
  apply matrix_order_rank hr (P (E (blockAction F h))) hh
  · simpa only [map_pow, map_one] using congrArg (fun a => P (E a)) (block_period F h)
  intro s hs
  have he := congrArg (fun a => P (E a)) (block_sum_zero F h s hs)
  simpa only [map_sum, map_pow, map_zero] using he

end Fluct
