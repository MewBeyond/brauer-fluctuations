import Fluct.Pair
import Fluct.Logarithm

open Module Finset Matrix

noncomputable section
namespace Fluct

abbrev RealPair (M N : Type*) [AddCommGroup M] [AddCommGroup N] := M →ₗ[ℤ] N →ₗ[ℤ] ℝ

variable {M N P Q : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [AddCommGroup Q] {ι : Type*} [Fintype ι] [DecidableEq ι]

def realGram (B : RealPair M N) (x : ι → M) (y : ι → N) : Matrix ι ι ℝ :=
  Matrix.of (fun i j => B (x i) (y j))

def volume (B : RealPair M N) (x : ι → M) (y : ι → N) : ℝ :=
  |(realGram B x y).det|

def realPull (B : RealPair M N) (f : P →ₗ[ℤ] M) (g : Q →ₗ[ℤ] N) : RealPair P Q :=
  (((B.comp f).flip).comp g).flip

lemma gram_left (B : RealPair M N) (b : Basis ι ℤ M) (x : ι → M) (y : ι → N) :
    realGram B x y =
      ((algebraMap ℤ ℝ).mapMatrix (b.toMatrix x)).transpose * realGram B b y := by
  ext i j
  have he := congrArg (fun v => B v (y j)) (b.sum_repr (x i))
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,zsmul_eq_mul] at he
  simpa only [realGram,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,
    RingHom.mapMatrix_apply,Matrix.map_apply,Basis.toMatrix_apply,algebraMap_int_eq,
    Int.coe_castRingHom] using he.symm

lemma cast_det (A : Matrix ι ι ℤ) :
    |((algebraMap ℤ ℝ).mapMatrix A).det| = (A.det.natAbs:ℝ) := by
  rw [← RingHom.map_det, Int.cast_natAbs, Int.cast_abs]
  simp

lemma volume_left (B : RealPair M N) (b : Basis ι ℤ M) (u : Basis ι ℤ P)
    {f : P →ₗ[ℤ] M} (hf : Function.Injective f) (y : ι → N) :
    volume B (f ∘ u) y = idx f * volume B b y := by
  rw [volume, gram_left B b, Matrix.det_mul, abs_mul, Matrix.det_transpose, cast_det,
    idx_det u b hf, Basis.det_apply]
  rfl

lemma volume_flip (B : RealPair M N) (x : ι → M) (y : ι → N) :
    volume B.flip y x = volume B x y := by
  exact congrArg abs (Matrix.det_transpose (realGram B x y))

lemma volume_pull (B : RealPair M N) (b : Basis ι ℤ M) (c : Basis ι ℤ N)
    (u : Basis ι ℤ P) (v : Basis ι ℤ Q) {f : P →ₗ[ℤ] M} {g : Q →ₗ[ℤ] N}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    volume (realPull B f g) u v = (idx f:ℝ) * idx g * volume B b c := by
  change volume B (f ∘ u) (g ∘ v) = _
  rw [volume_left B b u hf, ← volume_flip, volume_left _ c v hg, volume_flip, mul_assoc]

lemma integral_volume {A : Pair M N} (h : Nondeg A) (B : RealPair M N)
    (he : ∀ x y, (A x y:ℝ) = B x y) (b : Basis ι ℤ M) (c : Basis ι ℤ N) :
    (disc A:ℝ) = volume B b c := by
  rw [disc_matrix h b c, ← cast_det]
  have hm : (algebraMap ℤ ℝ).mapMatrix (gram A b c) = realGram B b c := by
    ext i j
    simpa [gram,realGram] using he (b i) (c j)
  rw [hm]
  rfl

lemma volume_scaled {r : ℕ} (B : RealPair M N) (x : Fin r → M) (y : Fin r → N)
    {l : ℝ} (hp : 0 < l) :
    |(l • realGram B x y).det| / l^r = volume B x y := by
  rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_of_pos (pow_pos hp r),
    mul_div_cancel_left₀ _ (pow_ne_zero _ hp.ne')]
  rfl

end Fluct
