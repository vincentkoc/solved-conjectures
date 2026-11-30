import CunninghamProductPairCoverage
import CunninghamOffsetFixedDivisor

/-! Prefixes missing a sufficiently long tail of a primitive-root period leave a seed at every offset. -/
namespace CunninghamChain.ShiftedDivisor
open Finset OffsetIncidence
open scoped Classical
noncomputable section

theorem incidence_survivor {q k L : ℕ} (pr : q.Prime) (odd : 2<q)
    (room : k+2*L≤q) (large : q^3<L^4) (h : ℕ) :
    ∃ x : ZMod q, x≠0 ∧ survives h k x := by
  let : Fact q.Prime := ⟨pr⟩
  by_cases kp : 0<k
  · by_cases full : orderOf (2:ZMod q)=q-1
    · by_cases zero : (h:ZMod q)+2=0
      · refine ⟨1,one_ne_zero,?_⟩
        intro i _
        have eq : (1:ZMod q)+h+1=0 := by linear_combination zero
        simp [eq]
      · have two : (2:ZMod q)≠0 := by
          exact_mod_cast (ZMod.natCast_eq_zero_iff 2 q).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) odd)
        let A := (range L).image fun j => (2:ZMod q)^j
        have card : A.card=L := by
          have inj : Set.InjOn (fun j => (2:ZMod q)^j) (range L) := by
            intro i hi j hj e
            have hi' := mem_range.mp hi
            have hj' := mem_range.mp hj
            exact pow_injOn_Iio_orderOf (show i<orderOf (2:ZMod q) by omega)
              (show j<orderOf (2:ZMod q) by omega) e
          rw [card_image_of_injOn inj,card_range]
        have nz (z) (hz : z∈A) : z≠0 := by
          obtain ⟨j,_,rfl⟩ := mem_image.mp hz
          exact pow_ne_zero _ two
        obtain ⟨a,ha,b,hb,c,hc,d,hd,eq⟩ :=
          two_products A nz (by rwa [card]) (div_ne_zero zero two)
        have sum : 2*(a*b)+2*(c*d)=(h:ZMod q)+2 := by
          have e := (eq_div_iff two).mp eq
          linear_combination e
        have good (u v : ZMod q) (hu : u∈A) (hv : v∈A) (i : ℕ) (hi : i<k) :
            2^i*(2*(u*v))≠1 := by
          obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
          obtain ⟨e,he,rfl⟩ := mem_image.mp hv
          have jlt := mem_range.mp hj
          have elt := mem_range.mp he
          intro bad
          have pow : (2:ZMod q)^(i+(1+(j+e)))=1 := by simpa only [pow_add,pow_one] using bad
          exact Nat.not_dvd_of_pos_of_lt (show 0 < i + (1 + (j + e)) by omega)
            (show i + (1 + (j + e)) < orderOf (2:ZMod q) by omega) (orderOf_dvd_of_pow_eq_one pow)
        let x : ZMod q := 1-2*(c*d)
        have ok : survives h k x := by
          have up : x+h+1=2*(a*b) := by dsimp [x];linear_combination -sum
          have down : 1-x=2*(c*d) := by dsimp [x];ring
          intro i hi
          rw [up,down]
          exact ⟨good a b ha hb i hi,good c d hc hd i hi⟩
        exact ⟨x,survives_unit kp ok,ok⟩
    · obtain ⟨x,nz,ok⟩ := nonprimitive_survivor pr odd full h
      exact ⟨x,nz,ok k⟩
  · exact ⟨1,one_ne_zero,fun i hi => False.elim (by omega)⟩

theorem incidence_exponent_zero {q k L : ℕ} (pr : q.Prime) (odd : 2<q)
    (room : k+2*L≤q) (large : q^3<L^4) (h : ℕ) : localExponent h k q=0 := by
  obtain ⟨x,nz,ok⟩ := incidence_survivor pr odd room large h
  obtain ⟨a,pos,_,val⟩ := realize_survivor pr nz ok
  have low := (offset_minimum h k pr).2 a pos
  omega

#print axioms incidence_survivor
#print axioms incidence_exponent_zero
end
end CunninghamChain.ShiftedDivisor
