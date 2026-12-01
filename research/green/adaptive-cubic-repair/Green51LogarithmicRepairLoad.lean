import Green51RepairWindowCalibration
import Green51MesoscopicShearRank
import Green51SparseCoverTimeEnvelopes

/-! # Calibrating the adaptive graph to a growing logarithmic load -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51SparseOrbitCounts Green51PowerOrbitOptima Green51SparseCoverTime
open Green51RandomCubicWindow
open scoped Classical Topology

namespace Green51AdaptiveShearRepair

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem orbit_error_size (d : ℕ) :
    0<orbitError K d ∧ 1≤(orbit K d).card*orbitError K d := by
  let h : ℝ := (orbit K d).card
  let q : ℝ := Fintype.card K
  have hp : 0<h := by dsimp only [h];exact_mod_cast card_pos.mpr (orbit_nonempty (K:=K) d)
  have qp : 1≤q := by dsimp only [q];exact_mod_cast (show 1≤Fintype.card K from Fintype.card_pos)
  have qp' : 0<q := lt_of_lt_of_le zero_lt_one qp
  have root := Real.one_le_sqrt.mpr qp
  change 0<h/q+Real.sqrt q/h ∧ 1≤h*(h/q+Real.sqrt q/h)
  constructor
  · positivity
  · rw [mul_add,mul_div_cancel₀ _ hp.ne']
    linarith [mul_nonneg hp.le (div_nonneg hp.le qp'.le)]

noncomputable def targetMass (ε : ℝ) : ℝ := max 1 (-(Real.log ε)/2)

theorem target_le {ε h : ℝ} (pos : 0<ε) (large : 1≤h) (scale : 1≤h*ε) : targetMass ε≤h := by
  have inv : 1/ε≤h := (div_le_iff₀ pos).mpr scale
  have log := Real.log_le_sub_one_of_pos (one_div_pos.mpr pos)
  rw [Real.log_div (by norm_num) pos.ne',Real.log_one,zero_sub] at log
  exact max_le large (by linarith)

theorem choose_rows {m : ℕ} (dim : Fintype.card K=2^m) (e : ℕ) :
    let d := 2^(e+m)-3
    let T := targetMass (orbitError K d)
    ∃ n≤2*m,T/2≤loadAt K m e n ∧ loadAt K m e n≤T := by
  let d := 2^(e+m)-3
  let h : ℝ := (orbit K d).card
  let q : ℝ := Fintype.card K
  let ε := orbitError K d
  have εp := orbit_error_size (K:=K) d
  have hp : 1≤h := by dsimp only [h];exact_mod_cast (show 1≤(orbit K d).card from card_pos.mpr (orbit_nonempty d))
  have qp : 1≤q := by dsimp only [q];exact_mod_cast (show 1≤Fintype.card K from Fintype.card_pos)
  have cap : h≤q := by dsimp only [h,q];exact_mod_cast card_le_univ (orbit K d)
  have upper : targetMass ε≤q*h := (target_le εp.1 hp εp.2).trans (le_mul_of_one_le_left (by linarith) qp)
  have den : (2:ℝ)^(2*m)=q^2 := by
    rw [Nat.mul_comm, pow_mul]
    change _=((Fintype.card K:ℝ)^2)
    rw [dim,Nat.cast_pow,Nat.cast_ofNat]
  have small : q*h/(2:ℝ)^(2*m)≤targetMass ε := by
    apply le_trans _ (le_max_left _ _)
    rw [den]
    apply (div_le_one (by positivity : 0<q^2)).mpr
    nlinarith [mul_le_mul_of_nonneg_left cap (by linarith : 0≤q)]
  obtain ⟨n,le,lo,hi⟩ := dyadic_crossing (by positivity : 0≤q*h) small upper
  exact ⟨n,le,by simpa only [loadAt,rate,mul_one_div,q,h,d] using lo,
    by simpa only [loadAt,rate,mul_one_div,q,h,d] using hi⟩

theorem target_grows {ε : ℕ → ℝ} (pos : ∀ i,0<ε i) (zero : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i => targetMass (ε i)) atTop atTop := by
  have log := Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨zero,Eventually.of_forall pos⟩)
  have grow : Tendsto (fun i => -(Real.log (ε i))) atTop atTop := tendsto_neg_atBot_atTop.comp log
  have half := grow.atTop_mul_const (by norm_num : (0:ℝ)<1/2)
  apply tendsto_atTop_mono _ half
  intro i
  change -(Real.log (ε i)) * (1 / 2) ≤ max 1 (-(Real.log (ε i))/2)
  simpa only [mul_one_div] using (le_max_right 1 (-(Real.log (ε i))/2))

end Green51AdaptiveShearRepair

#print axioms Green51AdaptiveShearRepair.orbit_error_size
#print axioms Green51AdaptiveShearRepair.targetMass
#print axioms Green51AdaptiveShearRepair.target_le
#print axioms Green51AdaptiveShearRepair.choose_rows
#print axioms Green51AdaptiveShearRepair.target_grows
