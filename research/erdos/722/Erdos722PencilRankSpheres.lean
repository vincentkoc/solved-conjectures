import Erdos722PencilOriginDistances
import Erdos722CompositumCoefficientRanks

/-! In relative degree two, the distance to a nonzero displacement in the
compositum is one in its own direction class and two in every other class. -/
namespace Erdos722.PencilDistances
open CompositumPencils OnePoint SublinePencils
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] (E F : Subfield K)
variable [Fintype E] [Fintype F]

def lands (x : K) (u d : localDirections E F) (n : ℕ) : Prop :=
  arrival (design E∪design F) ∞ (finiteFrame x (u.val:K)) n (↑(x+(d.val:K)))

theorem never_zero (x : K) (u d : localDirections E F) : ¬lands E F x u d 0 := by
  rw [lands,arrival_iff E F _ _ _ u.val.ne_zero,add_sub_cancel_left,at_zero]
  exact div_ne_zero d.val.ne_zero u.val.ne_zero

theorem always_two (size : Nat.card (↥(E⊔F))=(Nat.card F)^2) (x : K) (u d : localDirections E F) :
    lands E F x u d 2 := by
  rw [lands,arrival_iff E F _ _ _ u.val.ne_zero,add_sub_cancel_left]
  exact product_length_two E F size _ ((E⊔F).div_mem d.property u.property)

def exactCost (x : K) (u d : localDirections E F) (n : ℕ) : Prop :=
  lands E F x u d n ∧ ∀ i<n,¬lands E F x u d i

theorem cost_one (x : K) (u d : localDirections E F) : exactCost E F x u d 1 ↔
    classOf E F u=classOf E F d := by
  refine ⟨fun h ↦ (class_arrival_one E F x u d).mp h.1,fun h ↦ ⟨(class_arrival_one E F x u d).mpr h,?_⟩⟩
  intro i hi
  obtain rfl : i=0 := by omega
  exact never_zero E F x u d

theorem cost_two (size : Nat.card (↥(E⊔F))=(Nat.card F)^2) (x : K) (u d : localDirections E F) :
    exactCost E F x u d 2 ↔ classOf E F u≠classOf E F d := by
  refine ⟨fun h eq ↦ h.2 1 (by decide) ((class_arrival_one E F x u d).mpr eq),
    fun h ↦ ⟨always_two E F size x u d,?_⟩⟩
  intro i hi
  interval_cases i
  · exact never_zero E F x u d
  · exact fun a ↦ h ((class_arrival_one E F x u d).mp a)

def classCost (x : K) (c : directionClasses E F) (d : localDirections E F) (n : ℕ) : Prop :=
  ∃ u,classOf E F u=c ∧ exactCost E F x u d n

theorem class_one (x : K) (c : directionClasses E F) (d : localDirections E F) :
    classCost E F x c d 1 ↔ c=classOf E F d := by
  refine ⟨?_,?_⟩
  · rintro ⟨u,rfl,h⟩
    exact (cost_one E F x u d).mp h
  · rintro rfl
    exact ⟨d,rfl,(cost_one E F x d d).mpr rfl⟩

theorem class_two (size : Nat.card (↥(E⊔F))=(Nat.card F)^2) (x : K) (c : directionClasses E F)
    (d : localDirections E F) : classCost E F x c d 2 ↔ c≠classOf E F d := by
  refine ⟨?_,?_⟩
  · rintro ⟨u,rfl,h⟩
    exact (cost_two E F size x u d).mp h
  · obtain ⟨u,rfl⟩ := all_classes E F c
    exact fun h ↦ ⟨u,rfl,(cost_two E F size x u d).mpr h⟩

theorem component_spheres (size : Nat.card (↥(E⊔F))=(Nat.card F)^2) (x : K) (d : localDirections E F) :
    Nat.card {c // classCost E F x c d 1}=1 ∧
    Nat.card {c // classCost E F x c d 2}=Nat.card (directionClasses E F)-1 := by
  classical
  simp_rw [class_one E F x _ d,class_two E F size x _ d]
  let := Fintype.ofFinite (directionClasses E F)
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]

end Erdos722.PencilDistances

#print axioms Erdos722.PencilDistances.lands
#print axioms Erdos722.PencilDistances.never_zero
#print axioms Erdos722.PencilDistances.always_two
#print axioms Erdos722.PencilDistances.exactCost
#print axioms Erdos722.PencilDistances.cost_one
#print axioms Erdos722.PencilDistances.cost_two
#print axioms Erdos722.PencilDistances.classCost
#print axioms Erdos722.PencilDistances.class_one
#print axioms Erdos722.PencilDistances.class_two
#print axioms Erdos722.PencilDistances.component_spheres
