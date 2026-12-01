import HosoyaInertGapTranslations
import HosoyaOddPrimePowerCounts

/-! Exact affine mass at each ordered pair of valuations. -/
namespace Arxiv.«2211.10788».NormOrderGaps
open Finset OddHosoyaAction Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

private theorem multiple_count {q r s n : ℕ} [Fact q.Prime] [NeZero n] (eq : n=q^r*q^s) :
    (univ.filter fun x : ZMod n => q^r∣x.val).card=q^s := by
  have dv : q^r∣n := ⟨q^s,eq⟩
  let f := (ZMod.castHom dv (ZMod (q^r))).toAddMonoidHom
  have sur : Function.Surjective f := ZMod.castHom_surjective dv
  have count := f.ker.index_mul_card
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr sur] at count
  simp only [AddSubgroup.card_top,Nat.card_zmod,eq] at count
  have ker := Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : q.Prime).pos r) count
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at ker
  convert ker using 2
  ext x
  simp only [mem_filter,mem_univ,true_and,AddMonoidHom.mem_ker]
  change (q^r∣x.val) ↔ ZMod.castHom dv (ZMod (q^r)) x=0
  rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]

theorem layer_count {q h k : ℕ} [Fact q.Prime] (hk : h≤k) :
    (univ.filter fun x : ZMod (q^(k+1)) => LayerValue q h x).card=(q-1)*q^(k-h) := by
  let low := univ.filter fun x : ZMod (q^(k+1)) => q^h∣x.val
  let high := univ.filter fun x : ZMod (q^(k+1)) => q^(h+1)∣x.val
  have subset : high ⊆ low := fun x hx => mem_filter.mpr ⟨mem_univ _,(Motion.stepDvd q h).trans (mem_filter.mp hx).2⟩
  have eq : (univ.filter fun x : ZMod (q^(k+1)) => LayerValue q h x)=low \ high := by
    apply Finset.ext
    intro x
    rw [mem_filter,mem_sdiff]
    simp only [low,high,mem_filter,mem_univ,true_and,LayerValue]
  have l : low.card=q^(k-h+1) := multiple_count (by rw [←pow_add]; congr 1; omega)
  have u : high.card=q^(k-h) := multiple_count (by rw [←pow_add]; congr 1; omega)
  rw [eq,card_sdiff_of_subset subset,l,u,pow_succ,Nat.sub_mul,one_mul,mul_comm]

def motionWeight {q h k : ℕ} [Fact q.Prime] (M : Motion (q^(k+1))) : ℝ :=
  if M.slope=1 ∧ LayerValue q h M.source ∧ LayerValue q k M.target then 1 else 0

theorem motion_mass {q h k : ℕ} [Fact q.Prime] (hk : h≤k) :
    uniform (Motion (q^(k+1))) (motionWeight (h:=h))=
      ((q:ℝ)-1)/(q:ℝ)^(h+2*k+2) := by
  let n := q^(k+1)
  let w := fun z : (ZMod n)ˣ × ZMod n × ZMod n =>
    if z.1=1 ∧ LayerValue q h z.2.1 ∧ LayerValue q k z.2.2 then (1:ℝ) else 0
  have eq : (∑ M : Motion n, motionWeight (h:=h) M)=∑ z,w z := Equiv.sum_comp Motion.coordinates w
  have row (a : (ZMod n)ˣ) (x : ZMod n) :
      (∑ y : ZMod n, w (a,x,y))=if a=1 ∧ LayerValue q h x then ((q-1:ℕ):ℝ) else 0 := by
    by_cases A : a=1 <;> by_cases S : LayerValue q h x <;>
      simp [w,A,S,n,layer_count (q:=q) (le_refl k)]
  change (∑ M : Motion n, motionWeight (h:=h) M)/(Fintype.card (Motion n):ℝ)=_
  rw [eq,Fintype.card_congr Motion.coordinates,Fintype.card_prod,Fintype.card_prod,ZMod.card,ZMod.card_units_eq_totient,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,row]
  simp only [ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',mem_univ,if_true]
  simp only [sum_ite,Finset.sum_const,nsmul_eq_mul,n,layer_count hk]
  rw [Nat.totient_prime_pow_succ (Fact.out : q.Prime)]
  push_cast [Nat.cast_sub (Fact.out : q.Prime).one_le]
  have qp : (1:ℝ)<q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have nz : (q:ℝ)≠0 := by linarith
  have ne : (q:ℝ)-1≠0 := by linarith
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left,show 2*(h+d)=(h+d)+(h+d) by omega]
  simp only [pow_add,pow_one]
  field_simp
  ring

#print axioms layer_count
#print axioms motion_mass
end
end Arxiv.«2211.10788».NormOrderGaps
