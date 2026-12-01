import Erdos722PencilPathLowerBounds
import Erdos722PencilRankOneMoves
import Erdos722DirectionCosetComponents

/-! Reachability at each budget is equivalent to a product-length bound
on the displacement and membership in the prescribed direction coset. -/
namespace Erdos722.PencilDistances
open CompositumPencils OnePoint SublinePencils
open scoped Classical
variable {V : Type*}

def arrival (D : Finset (Finset V)) (t : V) (f : V × V) (n : ℕ) (z : V) : Prop :=
  ∃ g,Within D t f n g ∧ g.1=z

theorem arrival_relabel {W : Type*} (e : V ≃ W) {D : Finset (Finset V)} {C : Finset (Finset W)}
    (h : ∀ B,B∈D ↔ B.map e.toEmbedding∈C) (t : V) (f : V × V) (n : ℕ) (z : V) :
    arrival D t f n z ↔ arrival C (e t) (pairMap e f) n (e z) := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨_,(relabel_iff e h t f g n).mp hg,rfl⟩
  · rintro ⟨⟨a,b⟩,hg,eq⟩
    let g := (e.symm a,e.symm b)
    have mapped : pairMap e g=(a,b) := by simp [pairMap,g]
    refine ⟨g,(relabel_iff e h t f g n).mpr (mapped.symm ▸ hg),?_⟩
    exact e.injective (by simpa [g] using eq)

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] (E F : Subfield K)
variable [Fintype E] [Fintype F]

theorem budget_iff (x u y v : K) (hu : u≠0) (n : ℕ) :
    Within (design E∪design F) ∞ (finiteFrame x u) n (finiteFrame y v) ↔
    (∃ z,ProductSum E F n z ∧ y=x+u*z) ∧ ∃ w,directionProduct E F w ∧ v=u*w := by
  refine ⟨lower_coordinates E F hu n,?_⟩
  rintro ⟨⟨z,hz,rfl⟩,w,hw,rfl⟩
  exact (sum_move E F hz x u hu).append (pivot_product E F hu hw)

theorem arrival_iff (x u y : K) (hu : u≠0) (n : ℕ) :
    arrival (design E∪design F) ∞ (finiteFrame x u) n (↑y) ↔ ProductSum E F n ((y-x)/u) := by
  constructor
  · rintro ⟨g,hg,eq⟩
    obtain ⟨y',v,z,w,_,rfl,hz,_,ey,_⟩ := lower_fit E F hu hg
    have same : y'=y := OnePoint.coe_eq_coe.mp eq
    rwa [←same,ey,add_sub_cancel_left,mul_div_cancel_left₀ _ hu]
  · intro h
    have e : x+u*((y-x)/u)=y := by field_simp;ring
    refine ⟨finiteFrame y u,?_,rfl⟩
    simpa only [e] using sum_move E F h x u hu

theorem class_arrival_one (x : K) (u d : localDirections E F) :
    arrival (design E∪design F) ∞ (finiteFrame x (u.val:K)) 1 (↑(x+(d.val:K))) ↔
    classOf E F u=classOf E F d := by
  rw [arrival_iff E F _ _ _ u.val.ne_zero,add_sub_cancel_left,at_one,class_eq_product]
  constructor
  · rintro ⟨a,ha,b,hb,eq⟩
    have nz := div_ne_zero d.val.ne_zero u.val.ne_zero
    rw [eq] at nz
    exact ⟨a*b,⟨a,ha,left_ne_zero_of_mul nz,b,hb,right_ne_zero_of_mul nz,rfl⟩,
      by rw [←eq];field_simp⟩
  · rintro ⟨w,⟨a,ha,_,b,hb,_,rfl⟩,eq⟩
    exact ⟨a,ha,b,hb,by rw [eq,mul_div_cancel_left₀ _ u.val.ne_zero]⟩

end Erdos722.PencilDistances

#print axioms Erdos722.PencilDistances.arrival
#print axioms Erdos722.PencilDistances.arrival_relabel
#print axioms Erdos722.PencilDistances.budget_iff
#print axioms Erdos722.PencilDistances.arrival_iff
#print axioms Erdos722.PencilDistances.class_arrival_one
