import Fluct.SpecialValue
import Fluct.LatticeProduct

open Module Finset Real

noncomputable section
namespace Fluct

variable {q b n h m r : ℕ} {a C W : ℝ}

theorem projection_charge (hq : 2 ≤ q) (hh : 0 < h) (hr : r ≤ b)
    (hc : (b:ℝ) ≤ C) :
    ((2*r:ℕ):ℝ) * logQ q h ≤ 2 * h * C := by
  have ht : (r:ℝ) ≤ C := (Nat.cast_le.mpr hr).trans hc
  push_cast
  have he := mul_le_mul_of_nonneg_left (logQ_nat hq hh) (by positivity : 0 ≤ 2*(r:ℝ))
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) h)]

lemma base_charge (hq : 2 ≤ q) (hh : 0 < h) (hW : 1 ≤ W)
    (hc : complexity q b a W ≤ C) : h*|a| + b + 2*logQ q W ≤ 2*h*C := by
  have hv : (1:ℝ) ≤ h := by exact_mod_cast hh
  have ht := logQ_nn hq hW
  unfold complexity at hc
  nlinarith [abs_nonneg a, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) h),
    mul_nonneg (sub_nonneg.mpr hv) ht, mul_nonneg (sub_nonneg.mpr hv) (Nat.cast_nonneg (α := ℝ) b)]

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
  [IsAddTorsionFree M] [IsAddTorsionFree N] [Module.Finite ℤ M] [Module.Finite ℤ N]
  {p : Pair M N} {F : End ℤ M} {G : End ℤ N} {z : Fin b → AC} {B J : ℕ → ℝ}

lemma block_charge (hp : GoodPair p F G) (hr : finrank ℤ M ≤ b)
    (hw : Weil q z) (hW : 1 ≤ W) (hc : complexity q b a W ≤ C)
    (hh : 0 < h) (hl : Law q z a W h (B h) (fixDisc p F G h) (J h)) :
    logQ q (blockDisc p F G h) ≤ 4*C*h := by
  have hd : 1 ≤ (fixDisc p F G h:ℝ) := by exact_mod_cast hp.fixed_pos h
  have hx : 0 < (blockDisc p F G h:ℝ) := by exact_mod_cast hp.block_pos hh
  have hu : (blockDisc p F G h:ℝ) ≤ (h:ℝ)^(2*blockRank F h) * fixDisc p F G h := by
    exact_mod_cast block_determinant hp hh
  apply (logQ_mono hw.1 hx hu).trans
  rw [logQ_mul q (by positivity) (one_pos.trans_le hd), logQ_power]
  have hb : (b:ℝ) ≤ C := by linarith [complexity_ge hw.1 hW b a]
  linarith [projection_charge hw.1 hh ((block_rank_le F h).trans hr) hb,
    (hl.rough hw hW hd).trans (base_charge hw.1 hh hW hc)]

theorem disc_charge (hp : GoodPair p F G) (hr : finrank ℤ M ≤ b)
    (hw : Weil q z) (hW : 1 ≤ W) (hc : complexity q b a W ≤ C)
    (hm : 0 < m) (he : F^m = 1)
    (hl : ∀ h > 0, Law q z a W h (B h) (fixDisc p F G h) (J h)) (hn : 0 < n) :
    logQ q (fixDisc p F G n) ≤ 4*C*mass (active F m) ordinary n := by
  let A := (active F m).filter (· ∣ n)
  have hx : 0 < (fixDisc p F G n:ℝ) := by exact_mod_cast hp.fixed_pos n
  have hu : (fixDisc p F G n:ℝ) ≤ ∏ h ∈ A, (blockDisc p F G h:ℝ) := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (active_determinant hp hm he hn)
  have hh (h) (hd : h ∈ A) := (rank_budget hm hr F).pos h (mem_filter.mp hd).1
  apply (logQ_mono hw.1 hx hu).trans
  rw [logQ_prod _ _ _ (fun h hd => Nat.cast_pos.mpr (hp.block_pos (hh h hd))),
    mass, ← sum_filter, mul_sum]
  exact sum_le_sum fun h hd => block_charge hp hr hw hW hc (hh h hd) (hl h (hh h hd))

structure Control (q : ℕ) {b : ℕ} (z : Fin b → AC) (C : ℝ)
    (D : Finset ℕ) (E : ℕ → ℝ) : Prop where
  weil : Weil q z
  complexity : 2 + (b:ℝ) ≤ C
  budget : RankBudget D b
  nonneg : ∀ n, 0 ≤ E n
  charge : ∀ n > 0, E n ≤ 4*C + total z n / log q + 8*C*mass D ordinary n

theorem control_of_law (hp : GoodPair p F G) (hr : finrank ℤ M ≤ b)
    (hw : Weil q z) (hW : 1 ≤ W) (hc : complexity q b a W ≤ C)
    (hl : ∀ h > 0, Law q z a W h (B h) (fixDisc p F G h) (J h)) :
    ∃ D : Finset ℕ, Control q z C D (error q a B J) := by
  obtain ⟨m,hm,he⟩ := hp.first
  refine ⟨active F m,hw,(complexity_ge hw.1 hW b a).trans hc,
    rank_budget hm hr F,error_nn _ _ _ _, fun n hn => ?_⟩
  have hd : 1 ≤ (fixDisc p F G n:ℝ) := by exact_mod_cast hp.fixed_pos n
  apply ((hl n hn).envelope hw hW hd hc).trans
  linarith [disc_charge hp hr hw hW hc hm he hl hn]

end Fluct
