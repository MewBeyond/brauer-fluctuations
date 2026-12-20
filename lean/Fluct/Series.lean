import Fluct.Markov

open Finset Real

noncomputable section
namespace Fluct

def summand (C : ℝ) (E : ℕ → ℝ) (n : ℕ) := scaled C E n ^ 2
def remainder (C : ℝ) (E : ℕ → ℝ) (n : ℕ) := if cut C < n then summand C E n else 0

variable {b q n : ℕ} {z : Fin b → AC} {C : ℝ} {D : Finset ℕ} {E : ℕ → ℝ}

lemma zero_summand (C : ℝ) (E : ℕ → ℝ) : summand C E 0 = 0 := by
  simp [summand, scaled]

lemma global_summable (hbg : BiluGunHong) (hc : Control q z C D E) :
    Summable (summand C E) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (finite_energy hbg hc)

theorem global_square (hbg : BiluGunHong) (hc : Control q z C D E) :
    ∑' n, summand C E n ≤ globalConstant * shape C :=
  (global_summable hbg hc).tsum_le_of_sum_le (finite_energy hbg hc)

theorem classical_square (hbg : BiluGunHong) (hc : Control q z C D E) :
    ∑' n, summand C E n ≤ globalConstant * (C*(ell C)^2) :=
  (global_square hbg hc).trans (mul_le_mul_of_nonneg_left (shape_bound hc.ge) globalConstant_pos.le)

lemma remainder_summable (hbg : BiluGunHong) (hc : Control q z C D E) :
    Summable (remainder C E) := by
  apply Summable.of_nonneg_of_le _ _ (global_summable hbg hc)
  · intro i
    unfold remainder summand
    split <;> positivity
  · intro i
    unfold remainder summand
    split
    · exact le_rfl
    · exact sq_nonneg _

theorem global_tail (hbg : BiluGunHong) (hc : Control q z C D E) :
    ∑' n, remainder C E n ≤ tailConstant / C^4 := by
  apply (remainder_summable hbg hc).tsum_le_of_sum_le
  intro S
  unfold remainder summand
  rw [← Finset.sum_filter]
  exact tail_square hbg hc (fun _ hn => (mem_filter.mp hn).2)

theorem global_tail_uniform (hbg : BiluGunHong) (hc : Control q z C D E)
    {m : ℕ} (hm : 0 < m) :
    (∑' n, if m < n then summand C E n else 0) ≤
      tailConstant * C^10 / (m:ℝ)^(7/8:ℝ) := by
  have hr : Summable (fun n => if m < n then summand C E n else 0) := by
    apply Summable.of_nonneg_of_le _ _ (global_summable hbg hc)
    · intro n
      split
      · exact sq_nonneg _
      · exact le_rfl
    · intro n
      split
      · exact le_rfl
      · exact sq_nonneg _
  apply hr.tsum_le_of_sum_le
  intro S
  rw [← Finset.sum_filter]
  exact tail_uniform hbg hc hm (fun _ hn => (mem_filter.mp hn).2)

structure MeanResults (C : ℝ) (E : ℕ → ℝ) : Prop where
  complexity : 2 ≤ C
  positive : ∀ n, 0 ≤ E n
  mean : ∀ M : ℝ, 1 ≤ M → ∑ n ∈ Icc 1 ⌊M⌋₊, E n ≤ 34 * M * C^2
  dyadicCount : ∀ ε M : ℝ, 0 < ε → 1 ≤ M → CountAtMost (dyadic C E ε M) (68*C/ε)

structure Results (C : ℝ) (E : ℕ → ℝ) : Prop extends MeanResults C E where
  converges : Summable (summand C E)
  square : ∑' n, summand C E n ≤ globalConstant * shape C
  baseline : ∑' n, summand C E n ≤ globalConstant * (C*(ell C)^2)
  tailConverges : Summable (remainder C E)
  tail : ∑' n, remainder C E n ≤ tailConstant / C^4
  anyTail : ∀ m : ℕ, 0 < m → (∑' n, if m < n then summand C E n else 0) ≤
    tailConstant * C^10 / (m:ℝ)^(7/8:ℝ)
  globalCount : ∀ ε : ℝ, 0 < ε → CountAtMost (bad C E ε) (globalConstant * shape C / ε^2)

theorem Control.mean_results (hc : Control q z C D E) : MeanResults C E :=
  ⟨hc.ge,hc.nonneg,fun _ => mean_real hc,fun _ _ => dyadic_count hc⟩

theorem Control.results (hc : Control q z C D E) (hbg : BiluGunHong) : Results C E :=
  ⟨hc.mean_results,global_summable hbg hc,global_square hbg hc,classical_square hbg hc,
    remainder_summable hbg hc,global_tail hbg hc,fun _ => global_tail_uniform hbg hc,
    fun _ => global_count hbg hc⟩

end Fluct
