import Green51ReciprocalSemiprimeTail

/-! # Bounded reciprocal mass of failed comparable prime pairs -/

open scoped Pointwise

namespace Green51SemiprimeReadouts

open Finset Real Filter Topology Green51RootSizeSieve Green51OrdinaryPrimeSpectra

theorem block_cost (pnt : PrimeCountLaw) : ∃ C : ℝ, 0<C ∧ ∃ J : ℕ, ∀ j≥J,
    (bulkMass (2^(j+1))-bulkMass (2^j))*((j:ℝ)+1)^2 ≤ C := by
  obtain ⟨N,_,sieve⟩ := column_cutoffs pnt
  let l := log 2
  have lp : 0<l := log_pos (by norm_num)
  refine ⟨2048/l^2,by positivity,N,?_⟩
  intro j start
  let Y := 2^j
  have yn : 0<Y := pow_pos (by decide) _
  have yp : (0:ℝ)<Y := by exact_mod_cast yn
  have dy : 2^(j+1)=2*Y := by simp [Y,pow_succ,mul_comm]
  have big : N≤2*Y := by have gt := j.lt_two_pow_self; change j<Y at gt; omega
  have rate := (sieve _ big).2
  have lg : log ((2*Y:ℕ):ℝ)=((j:ℝ)+1)*l := by
    rw [←dy,Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_add,Nat.cast_one]
  have scaled : ((2*Y).primeCounting:ℝ)*(((j:ℝ)+1)*l) ≤ 4*(Y:ℝ) := by
    rw [←lg]
    push_cast at rate ⊢
    linarith only [rate]
  let D := bulkMass (2*Y)-bulkMass Y
  have sq := mul_self_le_mul_self (show 0≤((2*Y).primeCounting:ℝ)*(((j:ℝ)+1)*l) by positivity) scaled
  have base : D*(Y:ℝ)^2≤128*((2*Y).primeCounting:ℝ)^2 := dyadic_increment yn
  apply (le_div_iff₀ (sq_pos_of_pos lp)).mpr
  rw [dy]
  change D*((j:ℝ)+1)^2*l^2≤2048
  apply le_of_mul_le_mul_right (a:=(Y:ℝ)^2) _ (sq_pos_of_pos yp)
  calc
    _ = (D*(Y:ℝ)^2)*(((j:ℝ)+1)*l)^2 := by ring
    _ ≤ 128*((2*Y).primeCounting:ℝ)^2*(((j:ℝ)+1)*l)^2 := by gcongr
    _ ≤ 2048*(Y:ℝ)^2 := by nlinarith only [sq]

theorem inverse_step {D C x : ℝ} (c : 0≤C) (one : 1≤x) (cost : D*x^2≤C) :
    D+2*C/(x+1)≤2*C/x := by
  have pos : 0<x := by linarith
  have first := (le_div_iff₀ (sq_pos_of_pos pos)).mpr cost
  apply (add_le_add_left first _).trans
  field_simp
  nlinarith [mul_nonneg c (sub_nonneg.mpr one),mul_nonneg c pos.le,
    mul_nonneg (mul_nonneg c pos.le) (sub_nonneg.mpr one)]

theorem bulk_bound (pnt : PrimeCountLaw) : BddAbove (Set.range bulkMass) := by
  obtain ⟨C,cp,J,steps⟩ := block_cost pnt
  let top := bulkMass (2^J)+2*C/((J:ℝ)+1)
  have prefix_bound (j : ℕ) (start : J≤j) : bulkMass (2^j)+2*C/((j:ℝ)+1)≤top := by
    induction j, start using Nat.le_induction with
    | base => exact le_rfl
    | succ j start ih =>
      have delta := inverse_step cp.le (show (1:ℝ)≤(j:ℝ)+1 by have h := Nat.cast_nonneg (α:=ℝ) j; linarith) (steps j start)
      push_cast
      linarith only [delta,ih]
  refine ⟨top,?_⟩
  rintro _ ⟨X,rfl⟩
  let j := max X J
  have inc := mass_mono (show X≤2^j from (le_max_left ..).trans j.lt_two_pow_self.le)
  have b := prefix_bound j (le_max_right ..)
  have pos : 0≤2*C/((j:ℝ)+1) := by positivity
  linarith only [inc,b,pos]

theorem bulk_limit (pnt : PrimeCountLaw) :
    Tendsto bulkMass atTop (𝓝 (⨆ X,bulkMass X)) := tendsto_atTop_ciSup mass_mono (bulk_bound pnt)

end Green51SemiprimeReadouts

#print axioms Green51SemiprimeReadouts.block_cost
#print axioms Green51SemiprimeReadouts.inverse_step
#print axioms Green51SemiprimeReadouts.bulk_bound
#print axioms Green51SemiprimeReadouts.bulk_limit
