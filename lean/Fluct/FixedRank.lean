import Fluct.Trace
import Fluct.LatticeProduct
import Fluct.SpecialValue

open Module Finset
open scoped Classical

noncomputable section
namespace Fluct

def multiplicity {b : ℕ} (z : Fin b → AC) (n : ℕ) :=
  (univ.filter (fun i => incl (z i) ^ n = 1)).card

lemma multiplicity_le {b : ℕ} (z : Fin b → AC) (n : ℕ) : multiplicity z n ≤ b :=
  (card_filter_le _ _).trans (by simp)

variable {G M : Type*} [AddCommGroup G] [AddCommGroup M] [IsAddTorsionFree M]
  [Module.Finite ℤ M] {F : End ℤ G} {H : End ℤ M}

lemma fixed_rank (d : Equivariant F H) {n : ℕ} (hf : Full (d.inclusion n)) :
    finrank ℤ (d.recovered n) = finrank ℤ (fixed H n) := hf.rank

lemma total_rank (d : Equivariant F H) {b : ℕ} {z : Fin b → AC}
    (hp : Periodic H) (hf : ∀ n > 0, Full (d.inclusion n))
    (hr : ∀ n > 0, finrank ℤ (d.recovered n) = multiplicity z n) :
    finrank ℤ M ≤ b := by
  obtain ⟨m,hm,he⟩ := hp.trivializes
  have h : fixed H m = ⊤ := top_unique (fun x _ => he x)
  have e := (fixed_rank d (hf m hm)).symm.trans (hr m hm)
  rw [h, finrank_top] at e
  exact e.le.trans (multiplicity_le z _)

end Fluct
