import Fluct.PointExample

open Module Real Filter Topology

noncomputable section
namespace Fluct.Example

def half : RealPair ℤ ℤ :=
  LinearMap.toSpanSingleton ℤ (ℤ →ₗ[ℤ] ℝ) (LinearMap.toSpanSingleton ℤ ℝ (1/2))

lemma half_apply (x y : ℤ) : half x y = (x:ℝ)*y/2 := by
  simp only [half,LinearMap.toSpanSingleton_apply,LinearMap.smul_apply,zsmul_eq_mul]
  ring

theorem integral_height : HeightInputs (Y := tower) components half := by
  refine ⟨fun _ _ => rfl,?_,?_,?_⟩
  · intro x h
    have hu : half x 1 = 0 := h (1:ℤ)
    change (x:ℤ) = 0
    simpa [half_apply] using hu
  · intro y h
    have hu : half 1 y = 0 := h (1:ℤ)
    change (y:ℤ) = 0
    simpa [half_apply] using hu
  intro x hx y
  change ℤ at y
  change (↑(x.1):ZMod 2) = 0 at hx
  change ∃ m : ℤ, (m:ℝ) = half x.1 y
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx
  refine ⟨k*(y:ℤ),?_⟩
  rw [half_apply,hk]
  push_cast
  ring

def reg (n : ℕ) : ℝ := n * log 4 / 2

lemma bases : Regulator (X := tower) (Y := tower) 4 half reg := by
  intro n hn
  rw [rank_one]
  let u := (Basis.singleton (Fin 1) ℤ).map (axis n).symm
  refine ⟨u,u,?_⟩
  have he : axis n (u default) = 1 := by
    simp only [u,Basis.map_apply,Basis.singleton_apply,LinearEquiv.apply_symm_apply]
  rw [Matrix.det_unique,Matrix.smul_apply]
  change reg n = |((n:ℝ)*log (↑(4:ℕ))) * half (axis n (u default)) (axis n (u default))|
  rw [he,half_apply]
  norm_num [reg,abs_of_pos (Real.log_pos (by norm_num : (1:ℝ) < 4)),abs_mul]
  ring

def gamma : Fin (2*1) → ℂ := fun _ => 2

lemma weights : TraceWeights 4 gamma := by
  intro _
  norm_num [gamma]

theorem point_polynomial {n : ℕ} (hn : 0 < n) :
    (tower.tracePoints n:ℝ) = tracePoly gamma n 1 := by
  have h : (1:ℕ) ≤ 2^n := Nat.one_le_two_pow
  rw [trace_count hn,Nat.cast_pow,Nat.cast_sub h]
  have hh : (1:ℝ) ≤ 2^n := by exact_mod_cast h
  have hs : localNorm ((2:ℂ)^n) 1 = (2:ℝ)^n - 1 := by
    rw [localNorm,Complex.ofReal_one,mul_one,norm_sub_rev]
    have he : (2:ℂ)^n - 1 = ((↑((2:ℝ)^n-1)):ℂ) := by push_cast; rfl
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hh)]
  simp [tracePoly,gamma,hs]

lemma rank_formula (n : ℕ) : tower.arithmeticRank n = multiplicity singleton n := by
  rw [rank_one]
  simp [multiplicity,singleton]

lemma formula : LeadingBSD 4 singleton gamma 1 components tower (fun _ => 1) reg := by
  intro n hn
  have ht := trace_positive (by decide) weights hn
  have h := leading_limit (by decide) weights hn ht (rank_formula n)
  have he : special singleton n = 1 := by simp [special,skipNorm,singleton]
  rw [rank_one,he] at h
  rw [tower.arithmetic_count lang hn,no_torsion, mul_one, Nat.cast_one, one_mul,
    point_polynomial hn,tamagawa, rank_one]
  convert h using 2
  rw [reg,mul_one,Real.rpow_natCast]
  push_cast
  field_simp
  ring

/-- Positive trace, free rank one and a two-element group of components. -/
theorem positive_trace_model : BSDInputs 4 singleton gamma 1 components
    (Y := tower) half (fun _ => 1) reg :=
  ⟨unit_weil (by decide),weights,fun _ => point_polynomial,fun _ _ => rfl,
    lang,lang,unit_pair.first,unit_pair.first,integral_height,bases,fun n _ => rank_formula n,
    fun _ _ => one_pos,formula⟩

theorem explicit_normalization {n : ℕ} (hn : 0 < n) :
    normalizedReg 4 tower reg n = 1/2 := by
  have hp := log_pos (by norm_num : (1:ℝ) < 4)
  rw [normalizedReg,rank_one,reg,pow_one]
  push_cast
  field_simp

end Fluct.Example
