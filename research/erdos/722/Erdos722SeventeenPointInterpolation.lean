import Erdos722FourthPointFibers
import Erdos722BinaryFiveBlockEmbeddings

/-! Four framed embeddings pass the two-pencil test. Exactly two fourth
points split them into two equal fibers; each other fourth point separates
all four. This applies throughout the binary target extension family. -/
namespace Erdos722.SublineInterpolation
open Finset Matrix OnePoint SublineEmbeddings SublinePencils
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
variable (t s : OnePoint K) (a : GL (Fin 2) K) (b : GL (Fin 2) L)

def fourthPointProfile : Prop :=
  Nat.card (framedMaps E F t s a b)=4 ∧
    (fourthWithCount E F t s a b 2).card=2 ∧ (fourthWithCount E F t s a b 4).card=12 ∧
    ∀ x : K,x≠0 → x≠1 →
      let W := fourthImages E F t s a b x
      (W.card=2 ∨ W.card=4) ∧ ∀ w∈W,
        Nat.card {u : framedMaps E F t s a b // u.val (a • (↑x : OnePoint K))=w}=4/W.card

variable [CharP K 2] [CharP L 2]
omit [CharP L 2] in
theorem binary_fourth_profile {t s : OnePoint K} (ts : t≠s) (ep : E≠⊤) (ec : 2<Fintype.card E)
    (ef : Nat.card E=Nat.card F) (sk : Fintype.card K=16) (f : K →+* L) :
    fourthPointProfile E F t s a b := by
  obtain ⟨rk,two,four,one⟩ := binary_frame_degrees sk
  obtain ⟨q⟩ := solution_parameters E E F F ep ep ec ec ef ef ts a b ∅ f
  have count (e : ℕ) : fourthWithCount E F t s a b e=unusedOfDegree (∅ : Set K) e :=
    (fourth_count_eq E F t s a b f e).trans (fresh_options_eq_degrees E E F F ep ep ec ec ef ef ts a b ∅ f e)
  refine ⟨(Nat.card_congr (frameSolutionsEquiv E F t s a b f)).trans
    ((Nat.card_congr q).symm.trans ((valid_field_count ∅ f).trans rk)),(count 2) ▸ two,(count 4) ▸ four,?_⟩
  intro x x0 x1
  let W := fourthImages E F t s a b x
  have sz : W.card=nextDegree ∅ x := by
    rw [show W=fourthImages E F t s a b x from rfl,fourth_images_eq E F t s a b f,point_options_card E E F F ep ep ec ec ef ef ts]
  have dv := next_degree_dvd (∅ : Set K) x
  rw [rk] at dv
  have neq : nextDegree ∅ x≠1 := by
    intro eq
    have mem : x∈unusedOfDegree (∅ : Set K) 1 := by simp [unusedOfDegree,usedCoordinates,x0,x1,eq]
    rw [card_eq_zero.mp one] at mem
    exact notMem_empty x mem
  have small := Nat.le_of_dvd (by decide : 0<4) dv
  have divisors : ∀ j : Fin 5,j.val∣4 → j.val≠1 → j.val=2 ∨ j.val=4 := by decide
  have opts : W.card=2 ∨ W.card=4 := by
    rw [sz]
    exact divisors ⟨nextDegree ∅ x,Nat.lt_succ_of_le small⟩ dv neq
  refine ⟨opts,fun w hw ↦ ?_⟩
  rw [fourth_fibers_eq E F t s a b f]
  apply Nat.eq_div_of_mul_eq_right (show W.card≠0 by omega)
  change (fourthImages E F t s a b x).card*_ = 4
  rw [fourth_images_eq E F t s a b f] at hw ⊢
  exact (fresh_completion_product E E F F ep ep ec ec ef ef ts a b ∅ f x w hw).trans rk

#print axioms fourthPointProfile
#print axioms binary_fourth_profile
end Erdos722.SublineInterpolation
