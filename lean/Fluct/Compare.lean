import Fluct.RealGram

open Module

noncomputable section
namespace Fluct

variable {M N L U V : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  [AddCommGroup U] [AddCommGroup V]
  [IsAddTorsionFree M] [IsAddTorsionFree N] [IsAddTorsionFree L]
  [Module.Finite ℤ M] [Module.Finite ℤ N] [Module.Finite ℤ L]
  [Module.Finite ℤ U] [Module.Finite ℤ V]

theorem determinant_comparison {r : ℕ} (B : RealPair M N) {A : Pair L N}
    {e : L →ₗ[ℤ] M} {f : U →ₗ[ℤ] M} {g : V →ₗ[ℤ] N}
    (he : Full e) (hf : Full f) (hg : Full g) (ha : Nondeg A)
    (hi : ∀ x y, (A x y:ℝ) = B (e x) y)
    (u : Basis (Fin r) ℤ U) (v : Basis (Fin r) ℤ V) :
    volume (realPull B f g) u v * idx e = (idx f:ℝ) * idx g * disc A := by
  have hm : finrank ℤ M = r := hf.rank.symm.trans ((finrank_eq_card_basis u).trans (Fintype.card_fin r))
  have hn : finrank ℤ N = r := hg.rank.symm.trans ((finrank_eq_card_basis v).trans (Fintype.card_fin r))
  let b := (finBasis ℤ M).reindex (finCongr hm)
  let c := (finBasis ℤ N).reindex (finCongr hn)
  let l := (finBasis ℤ L).reindex (finCongr (he.rank.trans hm))
  rw [volume_pull B b c u v hf.inj hg.inj, integral_volume ha (realPull B e LinearMap.id) hi l c]
  change _ = (idx f:ℝ) * idx g * volume B (e ∘ l) c
  rw [volume_left B b l he.inj]
  ring

end Fluct
