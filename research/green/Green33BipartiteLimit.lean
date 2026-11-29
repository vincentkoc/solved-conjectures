import Green33BipartiteCertificate

/-! Limiting ordered difference counts and additive energy for two-piece cyclic almost-bases. -/
namespace Green33BipartiteEnergy
open Finset Filter Green33Multiplicity Green33TailEnergy
open scoped Pointwise Topology

private theorem mismatch {G : Type*} [DecidableEq G] (S : Finset G) (f g : G → ℕ) :
    ((S.filter fun t => f t ≠ g t).card : ℝ) ≤ ∑ t ∈ S, ((f t : ℝ) - g t)^2 := by
  calc
    _ = ∑ t ∈ S, if f t ≠ g t then (1 : ℝ) else 0 := by rw [← sum_filter]; simp
    _ ≤ _ := by
      apply sum_le_sum
      intro t _
      split_ifs with ne
      · rcases lt_or_gt_of_ne ne with h|h
        · have step : (f t : ℝ) + 1 ≤ g t := by exact_mod_cast Nat.succ_le_of_lt h
          nlinarith only [step, sq_nonneg ((f t : ℝ) - g t + 1)]
        · have step : (g t : ℝ) + 1 ≤ f t := by exact_mod_cast Nat.succ_le_of_lt h
          nlinarith only [step, sq_nonneg ((f t : ℝ) - g t - 1)]
      · exact sq_nonneg _

/-- A nonzero difference contributes one exception if either the total count is
different from two or the two internal counts disagree. -/
def exceptional {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (I J : Finset G) :=
  ((univ.erase (0:G)).filter fun t => diffReps (I∪J) t ≠ 2 ∨ diffReps I t ≠ diffReps J t).card

theorem exceptional_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (I J : Finset G) :
    (exceptional I J : ℝ) ≤ variance (I∪J) + discrepancy I J := by
  let S := univ.erase (0:G)
  have c := card_union_le (S.filter fun t => diffReps (I∪J) t ≠ 2)
    (S.filter fun t => diffReps I t ≠ diffReps J t)
  rw [←filter_or] at c
  have cap : (exceptional I J : ℝ) ≤
      ((S.filter fun t => diffReps (I∪J) t ≠ 2).card:ℝ) +
      ((S.filter fun t => diffReps I t ≠ diffReps J t).card:ℝ) := by exact_mod_cast c
  refine cap.trans (add_le_add ?_ (mismatch S (diffReps I) (diffReps J)))
  simpa only [Nat.cast_ofNat,variance,S] using mismatch S (diffReps (I∪J)) (fun _ => 2)

variable {N : ℕ → ℕ+}

/-- Observable consequences for a sequence of disjoint pieces. Energy counts ordered pairs. -/
structure CriticalProfile (I J : ∀ i, Finset (ZMod (N i))) : Prop where
  moments : Tendsto (fun i => (variance (I i∪J i)+discrepancy (I i) (J i))/(N i:ℝ)) atTop (𝓝 0)
  exceptions : Tendsto (fun i => (exceptional (I i) (J i):ℝ)/(N i:ℝ)) atTop (𝓝 0)
  left_size : Tendsto (fun i => ((I i).card:ℝ)/Real.sqrt (N i)) atTop (𝓝 (Real.sqrt 2/2))
  right_size : Tendsto (fun i => ((J i).card:ℝ)/Real.sqrt (N i)) atTop (𝓝 (Real.sqrt 2/2))
  energy : Tendsto (fun i => (∑ t,(reps (I i∪J i) t:ℝ)^2)/(N i:ℝ)) atTop (𝓝 6)

theorem critical_weighted (I J : ∀ i, Finset (ZMod (N i))) (dis : ∀ i,Disjoint (I i) (J i))
    (grow : Tendsto (fun i => (N i:ℕ)) atTop atTop)
    (size : Tendsto (fun i => ((I i∪J i).card:ℝ)/Real.sqrt (N i)) atTop (𝓝 (Real.sqrt 2)))
    (holes : Tendsto (fun i => ((univ\((I i∪J i)+(I i∪J i))).card:ℝ)/(N i:ℝ)) atTop (𝓝 0))
    (cost : Tendsto (fun i => (charge (I i) (J i):ℝ)/(N i:ℝ)) atTop (𝓝 0)) :
    CriticalProfile I J := by
  let A i := I i∪J i
  let q (i : ℕ) := (N i:ℝ)
  let k i := ((A i).card:ℝ)
  let v i := variance (A i)
  let d i := discrepancy (I i) (J i)
  have qp (i) : 0<q i := by dsimp only [q]; exact_mod_cast (N i).pos
  have vn i : 0≤v i := sum_nonneg fun _ _ => sq_nonneg _
  have dn i : 0≤d i := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨small,square⟩ := card_limits N (fun i => (A i).card) grow size
  have major := ((small.const_mul 7).add (holes.const_mul 4)).add (cost.const_mul 4)
  norm_num at major
  have both : Tendsto (fun i => (v i+d i)/q i) atTop (𝓝 0) := by
    apply squeeze_zero (fun i => div_nonneg (add_nonneg (vn i) (dn i)) (qp i).le) _ major
    intro i
    simpa only [add_div,mul_div_assoc,A,k,v,d,q] using
      div_le_div_of_nonneg_right (weighted_certificate (I i) (J i) (dis i)) (qp i).le
  have vl : Tendsto (fun i => v i/q i) atTop (𝓝 0) :=
    squeeze_zero (fun i => div_nonneg (vn i) (qp i).le)
      (fun i => div_le_div_of_nonneg_right (le_add_of_nonneg_right (dn i)) (qp i).le) both
  have dl : Tendsto (fun i => d i/q i) atTop (𝓝 0) :=
    squeeze_zero (fun i => div_nonneg (dn i) (qp i).le)
      (fun i => div_le_div_of_nonneg_right (le_add_of_nonneg_left (vn i)) (qp i).le) both
  have ex := squeeze_zero (fun i => div_nonneg (Nat.cast_nonneg (exceptional (I i) (J i))) (qp i).le)
    (fun i => div_le_div_of_nonneg_right (exceptional_le (I i) (J i)) (qp i).le) both
  let gap i := (((I i).card:ℝ)-(J i).card)/Real.sqrt (q i)
  have gl : Tendsto gap atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have upper := (dl.add small).sqrt
    simp only [add_zero,Real.sqrt_zero] at upper
    apply squeeze_zero (fun i => norm_nonneg _) _ upper
    intro i
    rw [Real.norm_eq_abs,←Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    dsimp only [gap]
    rw [div_pow,Real.sq_sqrt (qp i).le,←add_div]
    exact div_le_div_of_nonneg_right (imbalance_sq (I i) (J i) (dis i)) (qp i).le
  have ks i : k i=((I i).card:ℝ)+(J i).card := by
    dsimp only [k,A]; exact_mod_cast card_union_of_disjoint (dis i)
  change Tendsto (fun i => k i/Real.sqrt (q i)) atTop _ at size
  have left := ((size.add gl).div_const 2).congr (fun i =>
    show (k i/Real.sqrt (q i)+gap i)/2=((I i).card:ℝ)/Real.sqrt (q i) from by
      rw [ks]; dsimp only [gap]; ring)
  have right := ((size.sub gl).div_const 2).congr (fun i =>
    show (k i/Real.sqrt (q i)-gap i)/2=((J i).card:ℝ)/Real.sqrt (q i) from by
      rw [ks]; dsimp only [gap]; ring)
  have c := (tendsto_const_nhds (x:=(4:ℝ))).div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow)
  have energy := (((((square.const_mul 5).sub (small.const_mul 4)).sub_const 4).add c).add vl)
  norm_num at energy
  refine ⟨both,ex,by simpa using left,by simpa using right,energy.congr fun i => ?_⟩
  rw [variance_eq (I i∪J i),ZMod.card]
  change 5*(k i^2/q i)-4*(k i/q i)-4+4/q i+v i/q i=(5*k i^2-4*k i-4*q i+4+v i)/q i
  field_simp [(qp i).ne']

#print axioms exceptional_le
#print axioms critical_weighted
end Green33BipartiteEnergy
