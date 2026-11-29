import Erdos722MaximalFillingParameters
import Erdos722SelectedClassMass
import Erdos722SparseFlatIncidences

/-! # The exact mass of the maximum-point-group stratum -/
namespace Erdos722.MaximalMotions
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

private def linearColour (s : Colour) : Fibre ≃+ Fibre where
  toEquiv := rotateFibre s
  map_add' := move_add s

private theorem linear_count : Nat.card (Fibre ≃+ Fibre)=6 := by
  have bij : Function.Bijective linearColour := by
    constructor
    · intro p q eq
      exact move_faithful fun x => DFunLike.congr_fun eq x
    · intro e
      obtain ⟨s,hs⟩ := affine_fibre e.toEquiv
      refine ⟨s,AddEquiv.ext fun x => ?_⟩
      change move s x=e x
      have eq : e x=move s x+e 0 := hs x
      simpa only [map_zero,add_zero] using eq.symm
  rw [←Nat.card_congr (Equiv.ofBijective linearColour bij),Nat.card_eq_fintype_card]
  decide +kernel

private def omitOrigin (d : ℕ) : NormalGauge d ≃ ({x : Cube d // x≠0} → (Fibre ≃+ Fibre)) where
  toFun g x := g.val x.val
  invFun f := ⟨fun x => if hx : x=0 then AddEquiv.refl Fibre else f ⟨x,hx⟩,by simp⟩
  left_inv g := by
    apply Subtype.ext
    funext x
    by_cases hx : x=0
    · subst x; apply AddEquiv.ext; intro v; simpa using (g.prop v).symm
    · simp [hx]
  right_inv f := funext fun x => by simp [x.prop]

theorem gauge_count (d : ℕ) : Nat.card (NormalGauge d)=6^(2^d-1) := by
  rw [Nat.card_congr (omitOrigin d),Nat.card_fun,linear_count]
  congr 1
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  simp [Cube]

theorem labelled_maximal_count (hd : 3≤d) :
    Nat.card (MaxFilling d hd)=6^(2^d-1)*4^blockNumber (2^d) := by
  rw [←Nat.card_congr (maximalParameters hd),Nat.card_prod,gauge_count]
  congr 1
  change Nat.card ((cubeRule d).blocks → Fibre)=_
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=↥(cubeRule d).blocks),Fintype.card_coe,base_block_count (cubeRule d).isBlockDesign]
  simp [Cube,Fibre,Nat.card_eq_fintype_card,blockNumber]

def maximalClasses (d : ℕ) (hd : 3≤d) :=
  selectedClasses d hd fun S => S.card+1=4^(d+1)

theorem maximal_membership (hd : 3≤d) (a : AllFillings d) :
    fillingClass d hd a∈maximalClasses d hd ↔ Nat.card (automorphisms (design d hd a))=4^(d+1) := by
  rw [point_group_motions]
  simp only [maximalClasses,selectedClasses,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨b,hb,eq⟩
    rwa [motions_class hd eq] at hb
  · intro h
    exact ⟨a,h,rfl⟩

theorem maximal_class_mass (hd : 3≤d) :
    (maximalClasses d hd).card*4^(2^d)=6^(2^d-1)*4^(blockNumber (2^d)+d+1) := by
  rw [maximalClasses,selected_class_mass]
  let W (a : AllFillings d) := Nat.card (automorphisms (design d hd a))=4^(d+1)
  trans ∑ a : AllFillings d, if W a then (4:ℕ)^(d+1) else 0
  · apply sum_congr rfl
    intro a _
    by_cases h : W a
    · have scale : (motions (pathArray d hd) a).card+1=4^(d+1) := (point_group_motions hd a).symm.trans h
      simp only [if_pos h,scale,ite_true]
    · have ne : (motions (pathArray d hd) a).card+1≠4^(d+1) := fun eq => h ((point_group_motions hd a).trans eq)
      simp only [if_neg ne,if_neg h]
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have card : (univ.filter W).card=Nat.card (MaxFilling d hd) :=
    (Nat.card_eq_fintype_card.trans (Fintype.card_subtype W)).symm
  rw [card,labelled_maximal_count]
  change (6^(2^d-1)*4^blockNumber (2^d))*4^(d+1)=_
  rw [mul_assoc,←pow_add]
  congr 2

theorem maximal_class_count (hd : 3≤d) :
    (maximalClasses d hd).card=6^(2^d-1)*4^(blockNumber (2^d)+d+1-2^d) := by
  let n := 2^d
  have n8 : 8≤n := Nat.pow_le_pow_right (by decide : 0<2) hd
  have f : 24*blockNumber n=n*(n-1)*(n-2) := BinaryFlats.triple_block_number d
  have big : 24≤(n-1)*(n-2) := (by decide : 24≤7*6).trans (Nat.mul_le_mul (by omega) (by omega))
  have nb : n≤blockNumber n := by nlinarith only [f,Nat.mul_le_mul_left n big]
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0<4^n)
  change (maximalClasses d hd).card*4^(2^d)=_
  rw [maximal_class_mass,mul_assoc,←pow_add,Nat.sub_add_cancel (by change n≤blockNumber n+d+1;omega)]

theorem order_thirty_two :
    (maximalClasses 3 (by decide)).card=293534171136 := by
  rw [maximal_class_count]
  decide +kernel

#print axioms maximal_class_count
#print axioms order_thirty_two
#print axioms gauge_count
#print axioms labelled_maximal_count
#print axioms maximal_membership
#print axioms maximalClasses
#print axioms maximal_class_mass
end
end Erdos722.MaximalMotions
