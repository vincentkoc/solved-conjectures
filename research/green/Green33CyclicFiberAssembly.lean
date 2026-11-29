import Mathlib

/-! Assemble labeled kernel sets in a cyclic group whose quotient and
kernel orders may have a common divisor. -/
namespace Green33AllCofactorRepair
open Finset
open scoped Pointwise
variable {M P : ℕ+}

def place (a : ZMod M) (s : ZMod P) : ZMod (M*P) :=
  ((a.val+M.val*s.val:ℕ):ZMod (M*P))

theorem fiber_target (x : ZMod (M*P)) (a b : ZMod M)
    (label : a+b=(x.val:ZMod M)) :
    ∃ y:ZMod P,∀ s t:ZMod P,s+t=y→place a s+place b t=x := by
  have hd : (M.val:ℤ)∣(x.val:ℤ)-(a.val+b.val:ℤ):=by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp
    simpa using label
  obtain ⟨v,hv⟩:=hd
  refine ⟨(v:ZMod P),?_⟩
  intro s t eq
  have congr : (((s.val:ℤ)+t.val:ℤ):ZMod P)=(v:ZMod P):=by simpa using eq
  obtain ⟨e,he⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp congr
  have exactSum : ((a.val+M.val*s.val:ℕ):ℤ)+((b.val+M.val*t.val:ℕ):ℤ)
      + ((M*P).val:ℤ)*e = x.val := by
    change _+((M.val*P.val:ℕ):ℤ)*e=x.val
    push_cast
    linear_combination -hv-(M.val:ℤ)*he
  have red:=congrArg (fun z:ℤ=>(z:ZMod (M*P))) exactSum
  have zero : ((M*P).val:ZMod (M*P))=0:=ZMod.natCast_self _
  simpa only [place,Int.cast_add,Int.cast_mul,Int.cast_natCast,zero,zero_mul,add_zero,
    ZMod.natCast_zmod_val] using red

theorem assemble {J : Type*} [Fintype J] [DecidableEq J] (label : J→ZMod M)
    (F : J→Finset (ZMod P)) (fills : ∀ z,∃ i j,label i+label j=z ∧ F i+F j=univ) :
    ∃ B:Finset (ZMod (M*P)),B+B=univ ∧ B.card≤∑ i,(F i).card := by
  let B:Finset (ZMod (M*P)):=univ.biUnion fun i=>(F i).image (place (label i))
  have member (i:J) {a:ZMod P} (ha:a∈F i) : place (label i) a∈B:=
    mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ ha⟩
  refine ⟨B,eq_univ_of_forall ?_,card_biUnion_le.trans (sum_le_sum (fun _ _=>card_image_le))⟩
  intro x
  obtain ⟨i,j,hit,full⟩:=fills (x.val:ZMod M)
  obtain ⟨y,converts⟩:=fiber_target x _ _ hit
  obtain ⟨a,ha,b,hb,eq⟩:=mem_add.mp (show y∈F i+F j by rw [full];exact mem_univ _)
  exact mem_add.mpr ⟨_,member i ha,_,member j hb,converts _ _ eq⟩

#print axioms fiber_target
#print axioms assemble
end Green33AllCofactorRepair
