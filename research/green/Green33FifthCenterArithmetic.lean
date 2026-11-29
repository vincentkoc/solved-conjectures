import Green33DilatedCubicDeficit

/-! Translating the center to zero and extracting the arithmetic
conditions used by the third- and fifth-power constraints. -/
namespace Green33FifthDeficit
open Finset Green33ReflectionRigidity
open scoped Classical Pointwise

theorem centered_translate {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D:Finset G) (c:G) (stable:reflectedPart D c=D) (full:D+D=univ)
    (onto:Function.Surjective (fun x:G=>x+x)) :
    ∃ A:Finset G, A.card=D.card ∧ reflectedPart A 0=A ∧ A+A=univ := by
  obtain ⟨d,hd⟩:=onto c
  change d+d=c at hd
  let A:=D.image (fun x=>x-d)
  refine ⟨A,card_image_of_injective _ (fun _ _ h=>sub_left_inj.mp h),?_,?_⟩
  · ext x
    constructor
    · exact fun h=>(mem_filter.mp h).1
    intro hx
    obtain ⟨a,ha,eq⟩:=mem_image.mp hx
    have hp:a∈reflectedPart D c:=stable.symm ▸ ha
    apply mem_filter.mpr
    refine ⟨hx,mem_image.mpr ⟨c-a,(mem_filter.mp hp).2,?_⟩⟩
    rw [←hd,←eq];abel
  · apply eq_univ_of_forall
    intro t
    have h:t+(d+d)∈D+D:=full.symm ▸ mem_univ _
    obtain ⟨a,ha,b,hb,eq⟩:=mem_add.mp h
    refine mem_add.mpr ⟨a-d,mem_image_of_mem _ ha,b-d,mem_image_of_mem _ hb,?_⟩
    calc a-d+(b-d)=(a+b)-(d+d):=by abel
         _=t:=by rw [eq,add_sub_cancel_right]

theorem order_arithmetic (m q:ℕ) (size:q+1=2*m^2) (phase:m%5=1) :
    q.Coprime 6 ∧ (2*(m:ZMod 5))=2 ∧ (q:ZMod 5)=1 := by
  have m5:m=5*(m/5)+1:=by omega
  have c5:(m:ZMod 5)=1:=by
    calc (m:ZMod 5)=((5*(m/5)+1:ℕ):ZMod 5):=congrArg _ m5
         _=1:=by push_cast; rw [show (5:ZMod 5)=0 by decide];simp
  have eq: (q:ZMod 5)+1=2*(m:ZMod 5)^2:=by simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using congrArg (fun n:ℕ=>(n:ZMod 5)) size
  have q5:(q:ZMod 5)=1:=by rw [c5] at eq;linear_combination eq
  have m2:m^2%3=0 ∨ m^2%3=1:=by
    rw [pow_two,Nat.mul_mod]
    have small:=Nat.mod_lt m (by decide:0<3)
    interval_cases m%3 <;> decide
  have q2:¬2∣q:=by omega
  have q3:¬3∣q:=by omega
  refine ⟨?_,by simp [c5],q5⟩
  rw [show 6=2*3 by decide,Nat.coprime_mul_iff_right]
  exact ⟨(Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr q2 |>.symm,
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr q3 |>.symm⟩

#print axioms centered_translate
#print axioms order_arithmetic
end Green33FifthDeficit
