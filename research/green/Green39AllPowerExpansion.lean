import Green39RestrictedSumCatalogue
import Green39GeneratorBudgets
import Green39SparsePowerPenalty
import Green39PowerCatalogueCosts

/-! # Diverging mixed expansion of every translate cover on all sparse power slices -/

open Filter Topology Real Finset Green39PowerSliceSizes Green39GeneratorBudgets Green39SparsePowerPenalty
open Green39SmallSumsetCoverTail Green39IndependentSliceProbability Green39TripleEntropy
open scoped Pointwise Classical

namespace Green39AllPowerExpansion

noncomputable def cutoff (r : ℕ) (θ d : ℝ) (N : ℕ) : ℕ :=
  ⌊growth r d (log N)*count (1-θ) N⌋₊

theorem failure {θ d R : ℝ} {r : ℕ} (tp : 0<θ) (half : θ≤1/2) (rp : 0<r)
    (dp : 0<d) (cut : d+(1-θ)/(r:ℝ)<θ) (power : 0<R) :
    ∀ᶠ N : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G], Fintype.card G=N →
      chance (smallMixedCover (G:=G) (count (1-θ) N) (cutoff r θ d N)) (count θ N) ≤ (N:ℝ)^(-R) := by
  let a := (1-θ)/(r:ℝ)
  let b := (d+θ-a)/2
  let u := (a+θ-b)/2
  have rr : 0<(r:ℝ) := by exact_mod_cast rp
  have ap : 0<a := div_pos (by linarith) rr
  have slack : d+a<θ := cut
  have db : d<b := by dsimp [b];linarith
  have au : a<u := by dsimp [u,b];linarith
  have up : 0<u := ap.trans au
  have gap : 0<(r:ℝ)*u-(1-θ) := by
    have e := (div_lt_iff₀ rr).mp au
    linarith only [e,mul_comm u (r:ℝ)]
  have sep : 0<(θ-b)-u := by dsimp [u,b];linarith
  have one : d≤1 := by linarith
  have lg : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [sizes tp half, rates tp half dp db one, lg.eventually (choose_cost gap),
    lg.eventually (entropy (r:=r) up), lg.eventually (polynomial_domination (C:=4002+R) sep (by positivity) 6),
    lg.eventually_ge_atTop (1:ℝ)] with N geo rate price catalogue dom zz
  intro G _ _ eq
  let z := log (N:ℝ)
  let h := count (1-θ) N
  let k := count θ N
  let L := d*(N:ℝ)^(1-θ)*z
  let K := growth r d z
  let s := length r u z
  have zp : 0<z := zero_lt_one.trans_le zz
  have nn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := geo.order;omega)
  have hz : (h:ℝ)≤(N:ℝ)^(1-θ) := Nat.floor_le (rpow_nonneg nn.le _)
  have rh : (N:ℝ)^(1-θ)=exp ((1-θ)*z) := by rw [rpow_def_of_pos nn,mul_comm]
  obtain ⟨kn,kz,kpow⟩ := powers rp dp one zz
  have encode : K^r*h < ((s+1).choose r : ℝ) :=
    (mul_le_mul (pow_le_pow_left₀ kn kz _) (hz.trans_eq rh) (by positivity) (pow_nonneg zp.le _)).trans_lt price
  have volume : K^(2*r-1)*h≤L := by
    rw [show K^(2*r-1)=d*z from kpow]
    dsimp [L]
    nlinarith only [mul_le_mul_of_nonneg_left hz (mul_nonneg dp.le zp.le)]
  obtain ⟨mp,mN,kN,pen⟩ := rate
  let E := ((N:ℝ)+1)*exp (-Green39NewmanSliceTail.exponent N k ⌊L⌋₊)
  have en : 0≤E := by dsimp [E];positivity
  have fixed (B : Finset G) (bc : B.card ≤ ⌊L⌋₊) : chance (fun A => A+B=univ) k ≤ E := by
    have f := Green39NewmanSliceTail.tail B geo.sample_pos (show k<Fintype.card G by rw [eq];exact kN)
      mp (show ⌊L⌋₊≤Fintype.card G by rw [eq];exact mN) bc
    rw [eq] at f
    exact f
  have fail := Green39RestrictedSumCatalogue.probability (geo.sample_pos.trans_le geo.sample_le_test) rp kn en encode volume fixed
  rw [eq] at fail
  apply fail.trans
  have ent := catalogue N geo.order (exp_log nn)
  have scaled : 6*exp (u*z)*z ≤ 4000*exp (u*z)*z^5 := by
    have pow : z ≤ z^5 := by nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ zz (n:=4)) zp.le]
    nlinarith only [mul_le_mul_of_nonneg_left pow (exp_nonneg (u*z)),mul_nonneg (exp_nonneg (u*z)) zp.le]
  have pref : (N:ℝ)+1 ≤ exp (2*z) := by
    rw [two_mul,exp_add,exp_log nn]
    have n : (2:ℝ)≤N := by exact_mod_cast geo.order
    nlinarith only [n,mul_nonneg (sub_nonneg.mpr n) nn.le]
  have gain := Green39PowerCatalogueCosts.saved (u:=u) (v:=θ-b) (mul_nonneg up.le zp.le) power zz dom
  calc
    _ ≤ exp (4000*exp (u*z)*z^5)*(exp (2*z)*exp (-(exp ((θ-b)*z)/z))) :=
      mul_le_mul (ent.trans (exp_le_exp.mpr scaled))
        (mul_le_mul pref (exp_le_exp.mpr (neg_le_neg pen)) (exp_nonneg _) (exp_nonneg _)) en (exp_nonneg _)
    _ ≤ (N:ℝ)^(-R) := by
      rw [←exp_add,←exp_add,rpow_def_of_pos nn]
      apply exp_le_exp.mpr
      change _ ≤ z*(-R)
      linarith only [gain,mul_comm z (-R)]

theorem parameters {θ : ℝ} (tp : 0<θ) (half : θ≤1/2) :
    ∃ r : ℕ, 0<r ∧ ∃ d : ℝ, 0<d ∧ d+(1-θ)/(r:ℝ)<θ := by
  obtain ⟨r,hr⟩ := exists_nat_gt ((1-θ)/θ)
  have rpos : (0:ℝ)<r := (div_pos (by linarith) tp).trans hr
  have left : (1-θ)/(r:ℝ)<θ := (div_lt_iff₀ rpos).mpr (by
    have e := (div_lt_iff₀ tp).mp hr;linarith only [e,mul_comm θ (r:ℝ)])
  refine ⟨r,by exact_mod_cast rpos,(θ-(1-θ)/(r:ℝ))/2,by linarith,by linarith⟩

theorem constant_failure {θ R : ℝ} (tp : 0<θ) (half : θ≤1/2) (power : 0<R) (D : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G], Fintype.card G=N →
      chance (smallMixedCover (G:=G) (count (1-θ) N) ⌊D*count (1-θ) N⌋₊) (count θ N) ≤ (N:ℝ)^(-R) := by
  obtain ⟨r,rp,d,dp,cut⟩ := parameters tp half
  have e : (0:ℝ)<(2*r-1:ℕ) := by exact_mod_cast (show 0<2*r-1 by omega)
  have lg : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have grow : Tendsto (fun n : ℕ => growth r d (log n)) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr e)).comp (lg.const_mul_atTop dp)
  filter_upwards [failure tp half rp dp cut power,grow.eventually_ge_atTop D] with N rate low
  intro G _ _ eq
  apply le_trans _ (rate G eq)
  apply Green39TypicalDifferenceSet.chance_mono
  rintro A ⟨T,S,cover,test,cap⟩
  exact ⟨T,S,cover,test,cap.trans (Nat.floor_le_floor (mul_le_mul_of_nonneg_right low (by positivity)))⟩

#print axioms constant_failure
#print axioms failure
#print axioms parameters

end Green39AllPowerExpansion
