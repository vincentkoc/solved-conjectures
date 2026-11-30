import Green39SparsePowerPenalty
import Green39PowerCatalogueCosts
import Green39PowerPairMaximum
import Green39UnequalCoverCompression

/-! # Expansion of every full translate cover on the power slices above one third -/

open Real Filter Topology Finset Green39PowerSliceSizes Green39PowerCatalogueCosts Green39TypicalPairMaximum
open Green39SparseSumFibres Green39SmallSumsetCoverTail Green39IndependentSliceProbability
open Green39TripleEntropy Green39DoubleSelectionBudgets Green39DoubleCatalogueCosts
open scoped Pointwise Classical

namespace Green39PowerMixedExpansion

theorem sparse_rate {θ d R : ℝ} (tp : 1/3<θ) (half : θ≤1/2) (dp : 0<d)
    (cut : d<(3*θ-1)/2) (rp : 0<R) :
    ∀ᶠ N : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G], Fintype.card G=N →
      chance (fun A : Finset G => sparse A (2*levels (count (1-θ) N)) ∧
        smallMixedCover (count (1-θ) N) (budget θ d N) A) (count θ N) ≤ exp (-R*log N) := by
  let b := (d+(3*θ-1)/2)/2
  let u := (1-θ)/2
  let v := θ-b
  have tpos : 0<θ := by linarith only [tp]
  have qp : 0<1-θ := by linarith
  have db : d<b := by dsimp [b];linarith
  have diff : 0<v-u := by dsimp [v,u,b];linarith
  have quarter : d≤1/4 := by linarith only [cut,half]
  have top : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := Green39PowerSliceSizes.grows qp
  filter_upwards [sizes tpos half,Green39SparsePowerPenalty.rates tpos half dp db (by linarith : d≤1),
    top.eventually (polynomial_domination (C:=4002+R) diff (by positivity) 6),
    ht.eventually (top.eventually (polynomial_domination (b:=1/2) (C:=40) (by norm_num) (by norm_num) 2)),
    ht.eventually (top.eventually_ge_atTop (1:ℝ)),top.eventually_ge_atTop (1:ℝ)] with N geom rate dom probeBig zh zz
  intro G _ _ eq
  subst N
  let N := Fintype.card G
  let k := count θ N
  let h := count (1-θ) N
  let m := budget θ d N
  let z := log (N:ℝ)
  let l := log (h:ℝ)
  obtain ⟨mp,mn,kn,pen⟩ := rate
  have np : 0<N := Fintype.card_pos
  have nn : 0<(N:ℝ) := by exact_mod_cast np
  have hp := geom.sample_pos.trans_le geom.sample_le_test
  have hr : 0<(h:ℝ) := by exact_mod_cast hp
  have zp := zero_lt_one.trans_le zz
  have lp := zero_lt_one.trans_le zh
  have lg : log (N:ℝ)≤4*l := by have := geom.lower_log;change z≤3*l at this;linarith only [this,lp]
  have pb : 40*l^2 ≤ exp (l/2) := by simpa only [one_div,inv_mul_eq_div] using probeBig
  obtain ⟨mass,fit,first,second⟩ := selection_costs l zh pb (exp_log hr) np lg (budget_fit geom dp quarter) (level_cost zh)
  let E := ((N:ℝ)+1)*exp (-Green39NewmanSliceTail.exponent N k m)
  have en : 0≤E := by dsimp [E];positivity
  have fixed (B : Finset G) (sz : B.card ≤ m) : chance (fun A => A+B=univ) k ≤ E :=
    Green39NewmanSliceTail.tail B geom.sample_pos kn mp mn sz
  have cat := Green39UnequalCoverCompression.catalogue_bound geom.sample_pos hp geom.volume en fixed mass fit first second
  have entropy := Green39DoubleCatalogueCosts.catalogue_exp geom.order zh lg (bounds zh pb).2.2.2.2.2
  have left : exp (l/2) ≤ exp (u*z) := exp_le_exp.mpr (by
    have e : l ≤ (1-θ)*z := geom.upper_log
    dsimp only [u]
    nlinarith only [e])
  have right : l≤z := by
    have e : l ≤ (1-θ)*z := geom.upper_log
    nlinarith only [e,mul_nonneg tpos.le zp.le]
  have price : exp (4000*exp (l/2)*l^5) ≤ exp (4000*exp (u*z)*z^5) :=
    exp_le_exp.mpr (by gcongr)
  have pref : (N:ℝ)+1≤exp (2*z) := by
    rw [show 2*z=z+z by ring,exp_add,exp_log nn]
    have no : (2:ℝ)≤N := by exact_mod_cast geom.order
    nlinarith only [no,mul_self_le_mul_self (by norm_num : (0:ℝ)≤2) no,mul_nonneg (sub_nonneg.mpr no) (by positivity : 0≤(N:ℝ))]
  have gain := saved (u:=u) (v:=v) (by dsimp [u];positivity : 0≤u*z) rp zz dom
  apply cat.trans
  calc
    _ ≤ exp (4000*exp (u*z)*z^5)*(exp (2*z)*exp (-(exp (v*z)/z))) :=
      mul_le_mul (entropy.trans price) (mul_le_mul pref (exp_le_exp.mpr (neg_le_neg pen)) (exp_nonneg _) (exp_nonneg _)) en (exp_nonneg _)
    _ ≤ exp (-R*z) := by
      rw [←exp_add,←exp_add]
      apply exp_le_exp.mpr
      linarith only [gain]

theorem failure {θ d R : ℝ} (tp : 1/3<θ) (half : θ≤1/2) (dp : 0<d)
    (cut : d<(3*θ-1)/2) (rp : 0<R) :
    ∀ᶠ N : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G], Fintype.card G=N →
      chance (smallMixedCover (G:=G) (count (1-θ) N) (budget θ d N)) (count θ N) ≤ (N:ℝ)^(-R) := by
  have more : 0<R+1 := by positivity
  filter_upwards [sparse_rate tp half dp cut more,Green39PowerPairMaximum.rare (by linarith : 0<θ) half more,
    eventually_ge_atTop (2:ℕ)] with N regular rare two
  intro G _ _ eq
  let k := count θ N
  let P := fun A : Finset G => sparse A (2*levels (count (1-θ) N))
  let Q := smallMixedCover (G:=G) (count (1-θ) N) (budget θ d N)
  have sub := Green39TypicalDifferenceSet.chance_mono k (P:=Q) (Q:=fun A => (P A ∧ Q A) ∨ ¬P A) (by
    intro A good
    by_cases h : P A
    · exact Or.inl ⟨h,good⟩
    · exact Or.inr h)
  have sum := (Green39SharpAffineHoles.chance_or k ..).trans (add_le_add (regular G eq) (rare G eq))
  have nn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  apply sub.trans (sum.trans ?_)
  rw [←two_mul,rpow_def_of_pos nn]
  have bound : (2:ℝ)≤exp (log (N:ℝ)) := by rw [exp_log nn];exact_mod_cast two
  apply (mul_le_mul_of_nonneg_right bound (exp_nonneg _)).trans
  rw [←exp_add]
  apply le_of_eq
  congr 1
  ring

#print axioms sparse_rate
#print axioms failure

end Green39PowerMixedExpansion
