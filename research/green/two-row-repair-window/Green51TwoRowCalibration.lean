import Green51LogarithmicRepairLoad

/-! # Calibrating a two-row interval for one-shear correction -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51SparseOrbitCounts Green51PowerOrbitOptima
open Green51RandomCubicWindow Green51AdaptiveShearRepair Green51SparseCoverTime
open scoped Classical Topology

namespace Green51RepairCapacity

noncomputable def tunedMass (ε : ℝ) : ℝ := max 1 ((7/8)*(-Real.log ε))

theorem tuned_le {ε h : ℝ} (pos : 0<ε) (large : 1≤h) (scale : 1≤h*ε) : tunedMass ε≤h := by
  have inv : 1/ε≤h := (div_le_iff₀ pos).mpr scale
  have log := Real.log_le_sub_one_of_pos (one_div_pos.mpr pos)
  rw [Real.log_div (by norm_num) pos.ne',Real.log_one,zero_sub] at log
  exact max_le large (by linarith)

theorem select_load {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]
    {m : ℕ} (dim : Fintype.card K=2^m) (e : ℕ) {T : ℝ}
    (low : 1≤T) (high : T≤((orbit K (2^(e+m)-3)).card:ℝ)) :
    ∃ n : ℕ,m ≤ n ∧ n≤2*m ∧ T/2≤loadAt K m e n ∧ loadAt K m e n≤T := by
  let h : ℝ := (orbit K (2^(e+m)-3)).card
  let q : ℝ := Fintype.card K
  have hp : 0<h := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (low.trans high)
  have qp : 1≤q := by dsimp [q];exact_mod_cast (show 1≤Fintype.card K from Fintype.card_pos)
  have hd : h≤q := by dsimp [h,q];exact_mod_cast card_le_univ (orbit K (2^(e+m)-3))
  have upper : T≤q*h := high.trans (le_mul_of_one_le_left hp.le qp)
  have qpow : (2:ℝ)^m=q := by dsimp only [q];rw [dim,Nat.cast_pow,Nat.cast_ofNat]
  have small : q*h/(2:ℝ)^(2*m)≤T := by
    apply le_trans _ low
    rw [Nat.mul_comm,pow_mul,qpow]
    apply (div_le_one (by positivity : 0<q^2)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hd (by linarith : 0≤q)]
  obtain ⟨n,cap,lo,hi⟩ := dyadic_crossing (by positivity : 0≤q*h) small upper
  have size := (div_le_iff₀ (show 0<(2:ℝ)^n by positivity)).mp (hi.trans high)
  have pow : (2:ℝ)^m≤(2:ℝ)^n := by rw [qpow];exact le_of_mul_le_mul_right (by linarith only [size,mul_comm h ((2:ℝ)^n)]) hp
  refine ⟨n,(pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp pow,cap,?_,?_⟩
  · simpa only [loadAt,rate,mul_one_div,q,h] using lo
  · simpa only [loadAt,rate,mul_one_div,q,h] using hi

theorem tuned_rows {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]
    {m : ℕ} (dim : Fintype.card K=2^m) (e : ℕ) :
    let T := tunedMass (orbitError K (2^(e+m)-3))
    ∃ n : ℕ,m ≤ n ∧ n≤2*m ∧ T/2≤loadAt K m e n ∧ loadAt K m e n≤T := by
  have h := orbit_error_size (K:=K) (2^(e+m)-3)
  apply select_load dim e (le_max_left _ _) (tuned_le h.1 _ h.2)
  exact_mod_cast (show 1≤(orbit K (2^(e+m)-3)).card from card_pos.mpr (orbit_nonempty _))

end Green51RepairCapacity

#print axioms Green51RepairCapacity.tunedMass
#print axioms Green51RepairCapacity.tuned_le
#print axioms Green51RepairCapacity.select_load
#print axioms Green51RepairCapacity.tuned_rows
