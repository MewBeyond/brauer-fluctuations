import Fluct.FiniteOrder

open Finset Real

noncomputable section
namespace Fluct

variable {b q n : ℕ} {z : Fin b → AC} {W a B D J : ℝ}

theorem exponent_nonnegative {B D J : ℕ → ℝ} (hw : Weil q z) (hW : 1 ≤ W)
    (hd : ∀ n > 0, 1 ≤ D n) (h : ∀ n > 0, Law q z a W n (B n) (D n) (J n)) : 0 ≤ a := by
  by_contra! ha
  have hv := logQ_nn hw.1 hW
  have han := neg_pos.mpr ha
  obtain ⟨m,hm⟩ := exists_nat_gt (((b:ℝ)+2*logQ q W)/(-a))
  have h0 : 0 < m := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hm)
  rw [div_lt_iff₀ (by linarith : 0 < -a)] at hm
  have ht := (le_abs_self _).trans ((h m h0).logs hw hW (hd m h0)).2
  linarith [(special_estimates hw m).2,logQ_nn hw.1 (hd m h0),logQ_nn hw.1 (h m h0).size]

lemma special_except (hw : Weil q z) (i : Fin b) (hn : incl (z i)^n ≠ 1) :
    special z n ≤ ‖1 - incl (z i)^n‖ * 2^b := by
  rw [special,← mul_prod_erase univ _ (mem_univ i),
    show skipNorm (1 - incl (z i)^n) = _ from if_neg (sub_ne_zero.mpr (Ne.symm hn))]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he (j : Fin b) : skipNorm (1 - incl (z j)^n) ≤ 2 := by
    rw [skipNorm]
    split
    · norm_num
    · exact chord_bound (hw.2.1 j) n
  apply (prod_le_prod (g := fun _ => (2:ℝ)) (fun _ _ => (skipNorm_pos _).le)
    (fun j _ => he j)).trans
  rw [prod_const]
  exact pow_le_pow_right₀ (by norm_num) (by simp)

theorem separated_roots (hw : Weil q z)
    (hs : ∀ n > 0, 1 ≤ special z n * W^2) : AllRoots z := by
  intro i
  by_contra h
  obtain ⟨t,ht⟩ := turn_angle (hw.2.1 i)
  obtain ⟨m,hm⟩ := exists_nat_gt (2 * (2:ℝ)^b * W^2)
  have hp : 0 < m := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hm)
  obtain ⟨r,_,hr⟩ := dirichlet t hp
  have hu : ‖1 - incl (z i)^r.den‖ * m ≤ (2:ℝ) := by
    rw [ht,pow_turn,← turn_sub_int _ r.num]
    have hd := mul_le_mul_of_nonneg_right (chord_upper ((r.den:ℝ)*t - r.num))
      (Nat.cast_nonneg (α := ℝ) m)
    linarith
  have hv := (hs r.den r.den_pos).trans (mul_le_mul_of_nonneg_right
    (special_except hw i (fun e => h ⟨_,r.den_pos,e⟩)) (sq_nonneg _))
  have ht' := mul_le_mul_of_nonneg_right hu (show 0 ≤ (2:ℝ)^b * W^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) m)]

def combined (B J : ℝ) := max (B*J) (B/J)

lemma combined_ge (hb : 1 ≤ B) (hj : 0 < J) : 1 ≤ combined B J := by
  rcases le_total 1 J with hl|hl
  · exact (one_le_mul_of_one_le_of_one_le hb hl).trans (le_max_left _ _)
  · exact ((one_le_div hj).mpr (hl.trans hb)).trans (le_max_right _ _)

lemma combined_log (hq : 2 ≤ q) (hb : 1 ≤ B) (hj : 0 < J) :
    |logQ q B - n*(0:ℝ)| + |logQ q J| = logQ q (combined B J) := by
  rw [mul_zero,sub_zero,abs_of_nonneg (logQ_nn hq hb)]
  have hp := one_pos.trans_le hb
  rcases le_total 1 J with hl|hl
  · rw [combined,max_eq_left (le_trans (div_le_self hp.le hl)
      (le_mul_of_one_le_right hp.le hl)),logQ_mul _ hp hj,abs_of_nonneg (logQ_nn hq hl)]
  · have hf : logQ q J ≤ 0 := by simpa [logQ] using logQ_mono hq hj hl
    rw [combined,max_eq_right ((mul_le_of_le_one_right hp.le hl).trans
      (le_div_self hp.le hj hl)),logQ_div _ hp hj,abs_of_nonpos hf,sub_eq_add_neg]

structure ZeroResults (q : ℕ) {b : ℕ} (z : Fin b → AC) (W C : ℝ) (E : ℕ → ℝ) : Prop where
  torsion : AllRoots z
  sharp : ∀ n > 0, E n ≤ b*logQ q 2 + 2*logQ q W
  point : ∀ n > 0, E n ≤ 2*C
  converges : Summable (summand C E)
  square : ∑' n, summand C E n ≤ 4*zetaTwo
  last : ∀ ε : ℝ, 0 < ε → ∀ n ∈ bad C E ε, (n:ℝ) < 2/ε

theorem zero_results {E : ℕ → ℝ} (hw : Weil q z) (hW : 1 ≤ W)
    (hs : ∀ n > 0, ∃ k : ℝ, 1 ≤ k ∧ E n = logQ q k ∧ k ≤ special z n * W^2) :
    ZeroResults q z W (complexity q b 0 W) E := by
  let C := complexity q b 0 W
  have hp : 0 < C := by
    change 0 < complexity q b 0 W
    exact lt_of_lt_of_le (by positivity) (complexity_ge hw.1 hW b 0)
  have hz : AllRoots z := by
    apply separated_roots (W := W) hw
    intro n hn
    obtain ⟨_,hk,_,he⟩ := hs n hn
    exact hk.trans he
  have ha (n) (hn : 0 < n) : 0 ≤ E n ∧ E n ≤ b*logQ q 2 + 2*logQ q W := by
    obtain ⟨k,hk,hr,he⟩ := hs n hn
    have hu := logQ_mono hw.1 (one_pos.trans_le hk) he
    rw [logQ_mul _ (special_pos z n) (pow_pos (one_pos.trans_le hW) _),logQ_power] at hu
    have hm : special z n ≤ (2:ℝ)^b := by
      apply le_trans (prod_le_prod (g := fun _ => (2:ℝ))
        (fun _ _ => (skipNorm_pos _).le) ?_)
      · simp
      intro j _
      rw [skipNorm]
      split
      · norm_num
      · exact chord_bound (hw.2.1 _) n
    have hl := logQ_mono hw.1 (special_pos z n) hm
    rw [logQ_power] at hl
    rw [hr]
    push_cast at hu
    exact ⟨logQ_nn hw.1 hk,hu.trans (add_le_add_right hl _)⟩
  have ht (n) (hn : 0 < n) : E n ≤ 2*C := by
    apply (ha n hn).2.trans
    unfold C complexity
    linarith [abs_nonneg (0:ℝ),Nat.cast_nonneg (α := ℝ) b,
      mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) b) (logQ_two hw.1)]
  have he (n : ℕ) : summand C E n ≤ 4 * (1/(n:ℝ)^2) := by
    by_cases hn : n = 0
    · simp [hn,zero_summand]
    have hn' := Nat.pos_of_ne_zero hn
    have hu : scaled C E n ≤ 2/(n:ℝ) := by
      rw [scaled, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right (ht n hn') (Nat.cast_nonneg (α := ℝ) n)]
    apply (pow_le_pow_left₀ (div_nonneg (ha n hn').1 (by positivity)) hu 2).trans
    rw [div_pow]
    norm_num
    exact le_of_eq (by ring)
  have hl := zetaTwo_sum.mul_left (4:ℝ)
  have hh := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) he hl.summable
  refine ⟨hz,fun n hn => (ha n hn).2,ht,hh,(hh.tsum_le_tsum he hl.summable).trans
    hl.tsum_eq.le,?_⟩
  intro ε hε n hn
  apply (lt_div_iff₀ hε).mpr
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [mul_comm (n:ℝ) ε]
  exact hn.2.trans_le (ht n hn.1)

end Fluct
