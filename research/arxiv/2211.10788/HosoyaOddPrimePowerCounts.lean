import HosoyaOddFirstLossMotions

/-! Uniform affine count of the first loss at each prime-power depth. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.Motion
open Finset
open scoped Classical
noncomputable section

private theorem kernel_size {l : ℕ} [Fact l.Prime] (e : ℕ) :
    (Finset.univ.filter (fun y : ZMod (l^(e+1)) => ZMod.castHom (stepDvd l e) (ZMod (l^e)) y=0)).card=l := by
  let f := (ZMod.castHom (stepDvd l e) (ZMod (l^e))).toAddMonoidHom
  have sur : Function.Surjective f := ZMod.castHom_surjective (stepDvd l e)
  have h := f.ker.index_mul_card
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr sur] at h
  simp only [AddSubgroup.card_top,Nat.card_zmod,pow_succ] at h
  have c : Nat.card f.ker=l := Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : l.Prime).pos _) h
  rw [Nat.card_eq_fintype_card] at c
  calc
    _ = (Finset.univ.filter fun y => y∈f.ker).card := by
      congr 1; ext y; simp only [Finset.mem_filter,Finset.mem_univ,true_and]; rfl
    _ = l := by simpa only [Fintype.card_subtype] using c

/-- Exact mass of a first failure at the next prime-power level. -/
theorem first_mass {l : ℕ} [Fact l.Prime] (e : ℕ) :
    Erdos478.FrobeniusCounts.uniform (Motion (l^(e+1))) (fun M => if fresh e M then (1:ℝ) else 0)=
      (1/(l:ℝ)^2)*(1/(l:ℝ)^3)^e := by
  let q := l^(e+1)
  let f := ZMod.castHom (stepDvd l e) (ZMod (l^e))
  let w := fun z : (ZMod q)ˣ × ZMod q × ZMod q =>
    if z.1=1 ∧ z.2.1=0 ∧ z.2.2≠0 ∧ f z.2.2=0 then (1:ℝ) else 0
  have eq : (∑ M : Motion q, if fresh e M then (1:ℝ) else 0)=∑ z,w z := by
    simp_rw [fresh_iff]
    exact Equiv.sum_comp coordinates w
  have cnt : (univ.filter (fun y : ZMod q => y≠0 ∧ f y=0)).card=l-1 := by
    have setEq : (univ.filter (fun y : ZMod q => y≠0 ∧ f y=0))=(univ.filter (fun y => f y=0)).erase 0 := by ext y; simp
    rw [setEq,card_erase_of_mem (by simp),kernel_size]
  have row (a : (ZMod q)ˣ) (s : ZMod q) :
      (∑ t : ZMod q, w (a,s,t))=if a=1 ∧ s=0 then ((l-1:ℕ):ℝ) else 0 := by
    by_cases A : a=1 <;> by_cases S : s=0
    · simp [w,A,S,cnt]
    · simp [w,S]
    · simp [w,A]
    · simp [w,A]
  change (∑ M : Motion q, if fresh e M then (1:ℝ) else 0)/Fintype.card (Motion q)=_
  rw [eq,Fintype.card_congr coordinates,Fintype.card_prod,Fintype.card_prod,ZMod.card,ZMod.card_units_eq_totient,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,row]
  simp only [ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  dsimp only [q]
  rw [Nat.totient_prime_pow_succ (Fact.out : l.Prime)]
  push_cast [Nat.cast_sub (Fact.out : l.Prime).one_le]
  have pos : (1:ℝ)<l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have nz : (l:ℝ)≠0 := by linarith
  have ne : (l:ℝ)-1≠0 := by linarith
  rw [div_pow,one_pow,show ((l:ℝ)^3)^e=((l:ℝ)^e)^3 by rw [←pow_mul,Nat.mul_comm,pow_mul]]
  field_simp
  ring

#print axioms first_mass

end
end Arxiv.«2211.10788».OddHosoyaAction.Motion
