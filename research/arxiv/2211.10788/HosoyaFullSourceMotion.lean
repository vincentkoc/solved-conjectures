import HosoyaOddJointRootLaw

/-! Counting the Frobenius motions that fix every source root. -/
namespace Arxiv.«2211.10788».HosoyaCoindexFibres
open Finset OddHosoyaAction Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

theorem full_source {n : ℕ} [NeZero n] (M : Motion n) :
    M.fixedCount false=n ↔ M.slope=1 ∧ M.source=0 := by
  have card : (univ : Finset (ZMod n)).card=n := by rw [card_univ,ZMod.card]
  change (univ.filter _).card=n ↔ _
  conv_lhs => rhs;rw [←card]
  rw [card_filter_eq_iff]
  simp only [mem_univ,forall_const,Motion.apply,Bool.false_eq_true,if_false]
  constructor
  · intro fixed
    have zero := fixed 0
    have one := fixed 1
    simp only [mul_zero,add_zero] at zero
    refine ⟨Units.ext ?_,zero⟩
    simpa [zero] using one
  · rintro ⟨a,s⟩ i
    simp [a,s]

theorem target_present {n : ℕ} [NeZero n] (M : Motion n) (s : M.slope=1) :
    0<M.fixedCount true ↔ M.target=0 := by
  simp only [Motion.fixedCount,card_pos,filter_nonempty_iff,mem_univ,true_and,Motion.apply,if_true,s,
    Units.val_one,one_mul,add_eq_right]
  simp

def statistic (n : ℕ) (joint : Bool) (c : Bool → ℕ) : ℝ :=
  if c false=n ∧ (joint=true → 0<c true) then 1 else 0

theorem statistic_eq {n : ℕ} [NeZero n] (joint : Bool) (M : Motion n) :
    statistic n joint M.fixedCount =
      if M.slope=1 ∧ M.source=0 ∧ (joint=true → M.target=0) then 1 else 0 := by
  unfold statistic
  simp only [full_source]
  by_cases s : M.slope=1
  · simp [s,target_present M s]
  · simp [s]

theorem affine_probability (n : ℕ) [NeZero n] (joint : Bool) :
    law (n:=n) (statistic n joint) = if joint then 1/((n:ℝ)^2*n.totient) else 1/((n:ℝ)*n.totient) := by
  let w := fun z : (ZMod n)ˣ × ZMod n × ZMod n =>
    if z.1=1 ∧ z.2.1=0 ∧ (joint=true → z.2.2=0) then (1:ℝ) else 0
  have sum_eq : (∑ M : Motion n,statistic n joint M.fixedCount)=∑ z,w z := by
    simp_rw [statistic_eq]
    exact Equiv.sum_comp Motion.coordinates w
  have row (a : (ZMod n)ˣ) (s : ZMod n) : (∑ t : ZMod n, w (a,s,t))=
      if a=1 ∧ s=0 then (if joint then (1:ℝ) else n) else 0 := by
    by_cases a1 : a=1 <;> by_cases s0 : s=0 <;> cases joint <;> simp [w,a1,s0,ZMod.card]
  change (∑ M : Motion n,statistic n joint M.fixedCount)/(Fintype.card (Motion n):ℝ)=_
  rw [sum_eq,Fintype.card_congr Motion.coordinates,Fintype.card_prod,Fintype.card_prod,ZMod.card,
    ZMod.card_units_eq_totient,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,row]
  simp only [ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',mem_univ,if_true,
    Nat.cast_mul]
  have hn : (n:ℝ)≠0 := by exact_mod_cast NeZero.ne n
  have ht : (n.totient:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  cases joint <;> simp only [Bool.false_eq_true,if_false,if_true] <;> field_simp

#print axioms full_source
#print axioms affine_probability
end
end Arxiv.«2211.10788».HosoyaCoindexFibres
