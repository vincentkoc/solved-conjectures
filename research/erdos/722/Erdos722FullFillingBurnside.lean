import Erdos722FullFillingOrbits

/-! # Burnside's lemma for unrestricted point-isomorphism classes of full fillings -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

def fillingClasses (d : ℕ) (hd : 3≤d) := (univ : Finset (AllFillings d)).image (fillingClass d hd)

@[instance_reducible] def shiftAction (d : ℕ) (hd : 3≤d) : AddAction (Cube d → Fibre) (AllFillings d) where
  vadd t a := translateFill a t
  zero_vadd a := translate_zero hd a
  add_vadd t u a := by change translateFill a (t+u)=translateFill (translateFill a u) t
                       rw [translate_add hd,add_comm]

def fixedCount {d : ℕ} (M : Matching (Cube d)) (t : Cube d → Fibre) :=
  Nat.card {a // Preserves M t a}

theorem filling_burnside (d : ℕ) (hd : 3≤d) :
    (fillingClasses d hd).card*4^(2^d) = ∑ t : Cube d → Fibre, fixedCount (pathArray d hd) t := by
  let G := Cube d → Fibre
  let X := AllFillings d
  let : AddAction G X := shiftAction d hd
  let Ω := AddAction.orbitRel.Quotient G X
  let F (a : X) : fillingClasses d hd := ⟨_,mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩
  have rel (a b : X) : AddAction.orbitRel G X a b ↔ fillingClass d hd b=fillingClass d hd a :=
    (filling_class_iff hd b a).symm
  let f : Ω → fillingClasses d hd := Quotient.lift F (fun a b h => Subtype.ext ((rel a b).mp h).symm)
  have bij : Function.Bijective f := by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with | _ a =>
        induction y using Quotient.inductionOn with | _ b =>
          intro eq
          exact Quotient.sound ((rel a b).mpr (congrArg Subtype.val eq).symm)
    · rintro ⟨C,hC⟩
      obtain ⟨a,_,rfl⟩ := mem_image.mp hC
      exact ⟨Quotient.mk _ a,rfl⟩
  let : Fintype Ω := Fintype.ofEquiv _ (Equiv.ofBijective f bij).symm
  let (t : G) : Fintype (AddAction.fixedBy X t) := Fintype.ofFinite _
  have orb : Fintype.card Ω=(fillingClasses d hd).card := by
    rw [Fintype.card_congr (Equiv.ofBijective f bij),Fintype.card_coe]
  have shifts : Fintype.card G=4^(2^d) := by simp [G,Fibre,Cube]
  have same (t : G) : Fintype.card (AddAction.fixedBy X t)=fixedCount (pathArray d hd) t := by
    change _=Nat.card {a : X // Preserves (pathArray d hd) t a}
    rw [← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro a
    change translateFill a t=a ↔ (pointForm 1 1 t).finsetCongr.finsetCongr _=_
    rw [translated_blocks]
    exact ⟨fun eq => congrArg (fun b => (system d hd b).blocks) eq,full_recovery d _ _ _⟩
  have h := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup G X
  change _ = Fintype.card Ω*Fintype.card G at h
  rw [orb,shifts] at h
  rw [← h]
  exact sum_congr rfl fun t _ => same t

/-- Burnside counts the excess above the free-orbit estimate by summing the
fixed fillings of nonzero shifts. -/
theorem filling_class_excess (d : ℕ) (hd : 3≤d) :
    let n := 2^d
    let total := 55296^(blockNumber n)
    let mass := (fillingClasses d hd).card*4^n
    total≤mass ∧ 3^(blockLoss d)*(mass-total)≤(4^n-1)*total := by
  let G := Cube d → Fibre
  let M := pathArray d hd
  let F := fixedCount M
  let T := 55296^(blockNumber (2^d))
  let S := (univ : Finset G).erase 0
  have zero : F 0=T := by
    have h (a : AllFillings d) : Preserves M 0 a := by
      change (pointForm 1 1 (0 : G)).finsetCongr.finsetCongr _=_
      rw [translated_blocks,translate_zero hd]
    change Nat.card {a : AllFillings d // Preserves M 0 a}=_
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv h),full_card]
  have full : (fillingClasses d hd).card*4^(2^d)= (∑ t∈S,F t) + T := by
    rw [filling_burnside]
    change (∑ t : G, F t)=_
    rw [← sum_erase_add _ F (mem_univ (0:G))]
    simp only [zero,S]
    congr 2
  have each (t : G) (ht : t∈S) : 3^(blockLoss d)*F t ≤ T :=
    one_translation M t (mem_erase.mp ht).1
  have many : S.card=4^(2^d)-1 := by
    rw [show S=(univ : Finset G).erase 0 from rfl,card_erase_of_mem (mem_univ _),card_univ]
    simp [G,Cube,Fibre]
  have bound := sum_le_sum each
  rw [← mul_sum,sum_const,nsmul_eq_mul,many] at bound
  change T≤_ ∧ _*(_-T)≤_*T
  rw [full,Nat.add_sub_cancel]
  exact ⟨Nat.le_add_left _ _,bound⟩

#print axioms fillingClasses
#print axioms shiftAction
#print axioms fixedCount
#print axioms filling_burnside
#print axioms filling_class_excess
end
end Erdos722.PathTransport
