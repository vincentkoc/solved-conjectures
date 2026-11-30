import HosoyaCompositeReaderTest
import HosoyaReaderResidueMass

/-! Exact joint Frobenius probability for simultaneous odd-index recovery. -/
namespace Arxiv.«2211.10788».OddIndexReaders
open Finset OddHosoyaAction Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

private theorem sign_sum {m n : ℕ} [NeZero m] [NeZero n] (hm : m∣n) (M : Motion n) :
    (∑ j : ℤˣ, eventValue (motionTest hm M j))=
      if M.slope=1 then unitWeight (ZMod.castHom hm (ZMod m) M.source) else 0 := by
  have units : (univ : Finset ℤˣ)={1,-1} := by
    ext a;simpa only [mem_univ,true_iff,mem_insert,mem_singleton] using Int.units_eq_one_or a
  rw [units,sum_insert (by decide : (1:ℤˣ)∉({-1}:Finset ℤˣ)),sum_singleton]
  simp only [eventValue,motionTest,source_unit_iff hm,unitWeight]
  split_ifs <;> simp_all

theorem exact_mass {m n : ℕ} [NeZero m] [NeZero n] (hm : m∣n) :
    uniform (Motion n × ℤˣ) (fun v => eventValue (motionTest hm v.1 v.2))=
      m.totient/(2*(n.totient:ℝ)*m) := by
  let w := fun x : ZMod n => unitWeight (ZMod.castHom hm (ZMod m) x)
  let row := fun z : (ZMod n)ˣ × ZMod n × ZMod n => if z.1=1 then w z.2.1 else 0
  have sum_eq : (∑ M : Motion n,if M.slope=1 then w M.source else 0)=∑ z,row z :=
    Equiv.sum_comp Motion.coordinates row
  have coords : (∑ z,row z)=(n:ℝ)*(∑ x,w x) := by
    rw [Fintype.sum_prod_type]
    simp only [row,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,
      ←Finset.mul_sum,Finset.sum_ite_irrel,Finset.sum_ite_eq',mem_univ,if_true,
      mul_zero]
  have h := unit_mean hm
  change (∑ x,w x)/(Fintype.card (ZMod n):ℝ)=m.totient/(m:ℝ) at h
  rw [ZMod.card] at h
  have card := Fintype.card_congr (Motion.coordinates (n:=n))
  rw [Fintype.card_prod,Fintype.card_prod,ZMod.card,ZMod.card_units_eq_totient] at card
  change (∑ v : Motion n × ℤˣ,eventValue (motionTest hm v.1 v.2))/(Fintype.card (Motion n × ℤˣ):ℝ)=_
  rw [Fintype.sum_prod_type]
  change (∑ M : Motion n,∑ j : ℤˣ,eventValue (motionTest hm M j))/_=_
  simp_rw [sign_sum hm]
  change (∑ M : Motion n,if M.slope=1 then w M.source else 0)/_=_
  rw [sum_eq,coords,Fintype.card_prod,card,show Fintype.card ℤˣ=2 by decide]
  push_cast
  have np : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have mp : (m:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have tp : (n.totient:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne n.totient)
  field_simp at h ⊢
  linear_combination h

#print axioms exact_mass
end
end Arxiv.«2211.10788».OddIndexReaders
