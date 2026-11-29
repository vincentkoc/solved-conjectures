import CunninghamSeriesPrimeBlocks

/-! Truncate the exceptional first-order term at k² and pass to the actual
convergent Bateman–Horn product. All estimates are uniform in the truncation. -/
namespace CunninghamChain.SeriesDeficit
open Finset Filter Real BatemanHornConjecture
open scoped Topology

noncomputable def eulerMass (k : ℕ) : ℝ := ∑ p∈k.primesLE,primeLog p
noncomputable def primitiveTheta (k : ℕ) : ℝ := ∑ p∈k.primesLE,artinLog p
noncomputable def deficit (k : ℕ) : ℝ := ∑ p∈(k^2).primesLE \ k.primesLE,linear k p
noncomputable def center (k : ℕ) : ℝ := k*eulerMass k-primitiveTheta k+deficit k

private lemma inclLE {a b : ℕ} (h : a≤b) : a.primesLE⊆b.primesLE := by
  intro p hp
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans h,Nat.prime_of_mem_primesLE hp⟩

private lemma inclBelow {a b : ℕ} (h : a<b) : a.primesLE⊆b.primesBelow := by
  intro p hp
  exact Nat.mem_primesBelow.mpr ⟨(Nat.le_of_mem_primesLE hp).trans_lt h,Nat.prime_of_mem_primesLE hp⟩

private lemma band {a b p : ℕ} (h : p∈b.primesLE \ a.primesLE) :
    p.Prime ∧ a<p ∧ p≤b := by
  obtain ⟨hb,ha⟩ := mem_sdiff.mp h
  obtain ⟨hi,prime⟩ := Nat.mem_primesLE.mp hb
  exact ⟨prime,lt_of_not_ge fun x => ha (Nat.mem_primesLE.mpr ⟨x,prime⟩),hi⟩

private lemma above {a b p : ℕ} (h : p∈b.primesBelow \ a.primesLE) :
    p.Prime ∧ a<p ∧ p<b := by
  obtain ⟨hb,ha⟩ := mem_sdiff.mp h
  obtain ⟨hi,prime⟩ := Nat.mem_primesBelow.mp hb
  exact ⟨prime,lt_of_not_ge fun x => ha (Nat.mem_primesLE.mpr ⟨x,prime⟩),hi⟩

noncomputable def blockBound (L k : ℕ) : ℝ :=
  (log 2+3)*Nat.primeCounting (2*k)+6*Real.sqrt (2*(k:ℝ))*Real.sqrt (Nat.primeCounting (2*k))+
  4*Nat.primeCounting (L*k)+4*(k:ℝ)/L

theorem remainder_sum {N k L : ℕ} (hk : 2≤k) (hL : 2≤L) (hN : L*k<N) :
    |∑ p∈N.primesBelow,remainder k p| ≤ blockBound L k := by
  let f (p : ℕ) := |remainder k p|
  have ab : k≤2*k := by omega
  have bc := Nat.mul_le_mul_right k hL
  have a := small_block hk ab
  have b := near_block hk (le_refl (2*k)) ((2*k).primesLE \ k.primesLE) (fun _ h => band h)
  have c := middle_block hk ((L*k).primesLE \ (2*k).primesLE) (fun _ h => band h)
  have d := far_block hk hL hN (N.primesBelow \ (L*k).primesLE) (fun _ h => above h)
  apply (abs_sum_le_sum_abs ..).trans
  rw [←sum_sdiff (inclBelow hN),←sum_sdiff (inclLE bc),←sum_sdiff (inclLE ab)]
  unfold blockBound
  linarith

theorem finite_decomposition {k N : ℕ} (hk : 2≤k) (hN : k^2<N) :
    log (BatemanHornPartialProduct (chainForms 1 k) N)-center k =
    (∑ p∈N.primesBelow,remainder k p)+(∑ p∈N.primesBelow \ (k^2).primesLE,linear k p) := by
  let A := k.primesLE
  let D := (k^2).primesLE
  let T := N.primesBelow
  let model (p : ℕ) : ℝ := if p≤k then (k:ℝ)*primeLog p-artinLog p else linear k p
  have ad : A⊆D := inclLE (by nlinarith)
  have dt : D⊆T := inclBelow hN
  have small : ∑ p∈A,model p=k*eulerMass k-primitiveTheta k := by
    rw [eulerMass,primitiveTheta,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun p hp => if_pos (Nat.le_of_mem_primesLE hp)
  have mid : ∑ p∈D \ A,model p=deficit k := by
    apply sum_congr rfl
    intro p hp
    exact if_neg (not_le.mpr (band hp).2.1)
  have far : ∑ p∈T \ D,model p=∑ p∈T \ D,linear k p := by
    apply sum_congr rfl
    intro p hp
    have lo := (above hp).2.1
    exact if_neg (by change k^2<p at lo;nlinarith)
  have total : ∑ p∈T,model p = center k+∑ p∈T \ D,linear k p := by
    rw [←sum_sdiff dt,←sum_sdiff ad,small,mid,far,center];ring
  rw [log_partial _ _ hk]
  change (∑ p∈T,localLog k p)-center k=(∑ p∈T,(localLog k p-model p))+_
  rw [sum_sub_distrib,total]
  ring

theorem uniform_expansion {k L : ℕ} (hk : 2≤k) (hL : 2≤L) :
    |log (chainConstant k)-center k|≤blockBound L k+(k:ℝ)*log 2/log k := by
  obtain ⟨positive,limit,_⟩ := chainConstant_spec (k:=k) (by omega)
  have logs := (Real.continuousAt_log positive.ne').tendsto.comp limit
  apply le_of_tendsto (f:=fun N : ℕ => |log (BatemanHornPartialProduct (chainForms 1 k) N)-center k|)
    (logs.sub_const _).abs
  filter_upwards [eventually_gt_atTop (max (k^2) (L*k))] with N large
  have top := lt_of_le_of_lt (le_max_left ..) large
  rw [finite_decomposition hk top]
  apply (abs_add_le ..).trans
  apply add_le_add (remainder_sum hk hL (lt_of_le_of_lt (le_max_right ..) large))
  have nonneg : 0≤∑ p∈N.primesBelow \ (k^2).primesLE,linear k p := by
    apply sum_nonneg
    intro p hp
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (roots_bounds hk (above hp).1).2)) (by positivity)
  rw [abs_of_nonneg nonneg]
  exact exceptional_linear hk _ (fun p hp => ⟨(above hp).1,(above hp).2.1⟩)

#print axioms remainder_sum
#print axioms finite_decomposition
#print axioms uniform_expansion
end CunninghamChain.SeriesDeficit
