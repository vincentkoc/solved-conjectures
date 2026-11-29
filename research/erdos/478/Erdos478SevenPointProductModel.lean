import Erdos478SignedProductOptimum
import Erdos478ReductionOfSignedProducts

/-! # Exact exceptional primes of a signed-product equality configuration -/
namespace Erdos478.WeightedProducts.SevenPointModel
open Finset SignedProducts IntegerModels

def exceptions : Finset ℕ :=
  {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,73,83,89,101,113,127,149,151,251,313}

private def A : Finset ℤ := {60,-15,150,-6}
private def B : Finset ℤ := {90,10,150,6}
private def P := numerators A B
private def S := signedNumerators P
private def multiple : ℕ := 420015929880835626299221756678936315624180198080000
private def records (F : Finset ℤ) : Prop := ∀ x∈F,∀ y∈F,x≠y → (y-x).natAbs ∣ multiple

attribute [local instance 2000] Finset.decidableDforallFinset Finset.decidableDExistsFinset
private instance (F : Finset ℤ) : Decidable (records F) := by unfold records;infer_instance

private theorem certificate :
    records (A∪B) ∧ records P ∧ records S ∧ (∀ x∈A∪B,x.natAbs∣multiple) ∧
    (∀ x∈A,∃ y∈A,x*y= -(30*30)) ∧ (∀ x∈B,∃ y∈B,x*y=30*30) ∧
    (A∪B).card=7 ∧ P.card=16 ∧ S.card=30 := by decide +kernel

private theorem exception_certificate :
    (∀ q∈exceptions,q.Prime) ∧ multiple ∣ (exceptions.prod id)^9 ∧
    (∀ q∈exceptions,∃ x∈S,∃ y∈S,x≠y ∧ q∣(y-x).natAbs) := by decide +kernel

variable {p : ℕ} [Fact p.Prime]

private theorem avoids (h : p∉exceptions) : ¬p∣multiple := by
  intro dvd
  have prime := (Fact.out : p.Prime)
  have f := prime.dvd_of_dvd_pow (dvd.trans exception_certificate.2.1)
  obtain ⟨q,hq,pq⟩ := (prime.prime.dvd_finsetProd_iff id).mp f
  rcases (Nat.dvd_prime (exception_certificate.1 q hq)).mp pq with one|eq
  · exact prime.ne_one one
  · exact h (eq ▸ hq)

private theorem preserves (F : Finset ℤ) (rec : records F) (ok : ¬p∣multiple)
    (D : ℤ) (d : (D:ZMod p)≠0) : (reduce (p:=p) D F).card=F.card := by
  apply card_image_of_injOn
  intro x hx y hy eq
  by_contra ne
  have cast := (div_left_inj' d).mp eq
  have dvd : (p:ℤ)∣y-x := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).mp cast
  exact ok ((show p∣(y-x).natAbs by simpa using Int.natAbs_dvd_natAbs.mpr dvd).trans (rec x hx y hy ne))

def evenPoints (p : ℕ) [Fact p.Prime] := reduce (p:=p) 30 A
def oddPoints (p : ℕ) [Fact p.Prime] := reduce (p:=p) 30 B

theorem equality_iff :
    (let E := evenPoints p
     let O := oddPoints p
     Reflected E O ∧ (∀ x∈E∪O,-x≠x) ∧ (E∪O).card=7 ∧
       (products E O).card=16 ∧ (signs (products E O)).card=30) ↔ p∉exceptions := by
  dsimp only [evenPoints,oddPoints]
  obtain ⟨points,prodRec,signRec,num,even,odd,sz,ps,ss⟩ := certificate
  constructor
  · rintro ⟨_,_,_,_,size⟩ bad
    obtain ⟨x,hx,y,hy,ne,dvd⟩ := exception_certificate.2.2 p bad
    rw [reduce_products,reduce_signs] at size
    have inj : Set.InjOn (fun n : ℤ => (n:ZMod p)/(30*30:ℤ)) (S:Set ℤ) := by
      apply card_image_iff.mp
      exact size.trans ss.symm
    have cast : (x:ZMod p)=(y:ZMod p) := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).mpr
      (Int.natAbs_dvd_natAbs.mp (by simpa using dvd))
    exact ne (inj hx hy (by simp only [cast]))
  · intro good
    have ok := avoids good
    have d : ((30:ℤ):ZMod p)≠0 := by
      intro z
      have div := (ZMod.intCast_zmod_eq_zero_iff_dvd (30:ℤ) p).mp z
      have nat : p∣30 := by simpa using Int.natAbs_dvd_natAbs.mpr div
      exact ok (nat.trans (by decide))
    have dd : (((30*30:ℤ)):ZMod p)≠0 := by rw [Int.cast_mul];exact mul_ne_zero d d
    refine ⟨reduce_reflected 30 d A B even odd,?_,?_,?_,?_⟩
    · intro x hx
      rw [reduce_union] at hx
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
      have nz : (n:ZMod p)≠0 := by
        intro eq
        have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp eq
        exact ok ((show p∣n.natAbs by simpa using Int.natAbs_dvd_natAbs.mpr dvd).trans (num n hn))
      have two : (2:ZMod p)≠0 := fun eq => ok (((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using eq)).trans (by decide))
      intro eq
      have z : 2*((n:ZMod p)/(30:ℤ))=0 := by rw [two_mul];simpa only [eq] using neg_add_cancel ((n:ZMod p)/(30:ℤ))
      exact (mul_ne_zero two (div_ne_zero nz d)) z
    · rw [reduce_union,preserves _ points ok 30 d,sz]
    · rw [reduce_products]
      exact (preserves P prodRec ok _ dd).trans ps
    · rw [reduce_products,reduce_signs]
      exact (preserves S signRec ok _ dd).trans ss

#print axioms equality_iff
end Erdos478.WeightedProducts.SevenPointModel
