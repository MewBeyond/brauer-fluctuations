import Fluct.Elliptic

open Real Filter Topology

noncomputable section
namespace Fluct

def ratio (q d : ℕ) (B : ℕ → ℕ) (n : ℕ) : ℝ :=
  log (B n) / (n * (d:ℝ) * log q)

def deviations (q d : ℕ) (B : ℕ → ℕ) (δ M : ℝ) : Set ℕ :=
  {n | δ < |ratio q d B n - 1| ∧ M < n ∧ (n:ℝ) ≤ 2*M}

variable {q d n : ℕ} {B D : ℕ → ℕ} {ε δ M : ℝ}

lemma nat_logQ (hq : 2 ≤ q) (k : ℕ) : 0 ≤ logQ q k := by
  by_cases hk : k = 0
  · simp [hk,logQ]
  exact logQ_nn hq (by exact_mod_cast Nat.pos_of_ne_zero hk)

theorem ratio_control (hq : 2 ≤ q) (hd : 0 < d) (hn : 0 < n) (he : 0 < ε)
    (hx : n ∉ bad (ellComplexity d) (ellError q d B D) ε) :
    |ratio q d B n - 1| ≤ 1 / (d:ℝ) + 13*ε := by
  have ht := le_of_not_gt (fun hb => hx ⟨hn,hb⟩)
  unfold ellError surfaceError ellComplexity at ht
  have hh := abs_le.mp (le_trans (le_add_of_nonneg_right (nat_logQ hq (D n))) ht)
  have hp : 0 < (n:ℝ)*d := by positivity
  rw [ratio, div_mul_eq_div_div_swap]
  change |logQ q (B n) / (n*(d:ℝ)) - 1| ≤ _
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,add_mul,
    show 1/(d:ℝ) * (n*d) = n by field_simp, abs_le]
  constructor <;> linarith [mul_pos he (Nat.cast_pos.mpr hn : (0:ℝ) < n), Nat.cast_nonneg (α := ℝ) n]

theorem deviation_count (hq : 2 ≤ q) (hd : 0 < d) (hm : 1 ≤ M)
    (hs : MeanResults (ellComplexity d) (ellError q d B D))
    (ht : 1/(d:ℝ) + 13*√((d:ℝ)/M) ≤ δ) :
    CountAtMost (deviations q d B δ M) (884 * M * √((d:ℝ)/M)) := by
  have hv := one_pos.trans_le hm
  have hp : 0 < (d:ℝ)/M := by positivity
  have he := Real.sqrt_pos.mpr hp
  have h := hs.dyadicCount _ _ he hm
  have hi : deviations q d B δ M ⊆ dyadic (ellComplexity d) (ellError q d B D) (√((d:ℝ)/M)) M := by
    intro n hn
    have hn' : 0 < n := by exact_mod_cast hv.trans hn.2.1
    refine ⟨?_,hn.2⟩
    by_contra hx
    exact hn.1.not_ge ((ratio_control hq hd hn' he hx).trans ht)
  refine ⟨h.1.subset hi, (Nat.cast_le.mpr (Set.ncard_le_ncard hi h.1)).trans (h.2.trans ?_)⟩
  rw [div_le_iff₀ he, mul_assoc, ← sq, Real.sq_sqrt hp.le, mul_assoc, mul_div_cancel₀ _ hv.ne']
  unfold ellComplexity
  linarith

theorem elliptic_convergence (q d : ℕ → ℕ) (B D : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (hq : ∀ i, 2 ≤ q i) (hd : ∀ i, 0 < d i) (hm : ∀ i, 1 ≤ M i)
    (hs : ∀ i, MeanResults (ellComplexity (d i)) (ellError (q i) (d i) (B i) (D i)))
    (h1 : Tendsto (fun i => (d i:ℝ)) atTop atTop)
    (h2 : Tendsto (fun i => M i / d i) atTop atTop) (hδ : 0 < δ) :
    Tendsto (fun i => ((deviations (q i) (d i) (B i) δ (M i)).ncard:ℝ) / M i)
      atTop (𝓝 0) := by
  have hr : Tendsto (fun i => √((d i:ℝ)/M i)) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply, inv_div, Real.sqrt_zero] using h2.inv_tendsto_atTop.sqrt
  have ht : Tendsto (fun i => 1/(d i:ℝ) + 13*√((d i:ℝ)/M i)) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply, one_div, mul_zero, add_zero] using
      h1.inv_tendsto_atTop.add (hr.const_mul 13)
  apply squeeze_zero' (g := fun i => 884*√((d i:ℝ)/M i))
  · exact Eventually.of_forall fun i => div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hm i))
  · filter_upwards [(tendsto_order.mp ht).2 δ hδ] with i hi
    have he := (deviation_count (hq i) (hd i) (hm i) (hs i) hi.le).2
    rw [div_le_iff₀ (one_pos.trans_le (hm i))]
    exact he.trans (le_of_eq (by ring))
  · simpa using hr.const_mul 884

end Fluct
