import Green41NineRotationThreshold
import Green41PrivateStripeWitnesses
import Green41NineStripeSymmetries

/-! # Each of the nine rotations is indispensable at the threshold -/

namespace Green41EssentialNineRotations

open Complex Green41 Green41NinePyjamaDirections Green41RotatedStripeProjection Green41PyjamaPhaseRows
open Green41NineRotationThreshold Green41PrivateStripeWitnesses Green41NineStripeSymmetries
open scoped ComplexConjugate Pointwise

theorem mirror {i j : Fin 3} {x : ℂ} (h : Private i j x) : Private (-i) (-j) (conj x) := by
  intro a b hb
  have p : Near (2/7) (proj (normal (-a) (-b)) x) := by
    rw [reflect,← reflected_proj (normal a b) (conj x)] at *
    simpa using hb
  obtain ⟨ha,hb'⟩ := Prod.mk.inj (h (-a) (-b) p)
  exact Prod.ext (neg_eq_iff_eq_neg.mp ha) (neg_eq_iff_eq_neg.mp hb')

theorem shift_private {i : Fin 3} {x : ℂ} (h : Private i 0 x) (j : Fin 3) :
    Private i j (root j*x) := by
  intro a b hb
  have e : normal a b = root j*normal a (b-j) := by
    simpa using shift a (b-j) j
  rw [e,rotated_proj _ _ _ (root_unit j)] at hb
  obtain ⟨ha,he⟩ := Prod.mk.inj (h a (b-j) hb)
  exact Prod.ext ha (sub_eq_zero.mp he)

theorem private_point (i j : Fin 3) :
    ∃ x, ∀ a b, Near (2/7) (proj (normal a b) x) ↔ (a,b)=(i,j) := by
  have hp : ∃ x, Private i 0 x := by
    fin_cases i
    · exact ⟨_,first⟩
    · exact ⟨_,second⟩
    · exact ⟨_,mirror second⟩
  obtain ⟨x,h⟩ := hp
  refine ⟨root j*x,?_⟩
  have pr := shift_private h j
  obtain ⟨c,d,good⟩ := hit (root j*x)
  have eq := pr c d good
  intro a b
  refine ⟨pr a b,?_⟩
  intro ab
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ab.trans eq.symm)
  exact good

theorem card_angles : angles.card=9 := by
  classical
  have inj : Function.Injective (fun p : Fin 3 × Fin 3 => arg (normal p.1 p.2)) := by
    rintro ⟨i,j⟩ ⟨a,b⟩ h
    obtain ⟨x,hx⟩ := private_point i j
    have mem := (rotated (normal_unit i j) x (2/7)).mpr ((hx i j).mpr rfl)
    change arg (normal i j) = arg (normal a b) at h
    rw [h] at mem
    exact ((hx a b).mp ((rotated (normal_unit a b) x _).mp mem)).symm
  rw [angles,Finset.card_image_of_injective _ inj]
  decide

theorem deletion_fails {θ : ℝ} (h : θ∈angles) :
    (⋃ φ ∈ angles.erase θ, exp ((φ:ℂ)*I) • pyjamaSet (2/7)) ≠ Set.univ := by
  classical
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨x,hx⟩ := private_point i j
  intro cover
  obtain ⟨φ,hφ,hmem⟩ := Set.mem_iUnion₂.mp (Set.eq_univ_iff_forall.mp cover x)
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hφ
  obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((hx a b).mp ((rotated (normal_unit a b) x _).mp hmem))
  exact ne rfl

end Green41EssentialNineRotations

#print axioms Green41EssentialNineRotations.card_angles
#print axioms Green41EssentialNineRotations.deletion_fails
