import Erdos722DisjointTestOrbits
import Erdos722QuadraticTestFailures

/-! One family of distinct tests tolerates adversarially erased circles for
all targets and all injections at once. -/
universe v
namespace Erdos722.CircleTestDistance
open Finset Matrix OnePoint ErasedDirections OffPencil SublinePencils QuadraticCircleRigidity
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

theorem robust_circle_tests (E : Subfield K) [Fintype E] (q : ℕ) (order : Fintype.card E=q)
    (large : 2<q) (square : Fintype.card K=q^2) (r : ℕ) (room : (r-1)*(2*q+4)^2<q*(q^2+1)) :
    ∃ T⊆design E,T.card=r*(2*q+4) ∧ ∀ {L : Type v} [Field L] [DecidableEq L] [Fintype L]
      (F : Subfield L) [Fintype F] (u : OnePoint K ↪ OnePoint L),
      ((failed E F u).Nonempty → r≤(T∩failed E F u).card) ∧
      ∀ X : Finset (Finset (OnePoint K)),X.card<r →
        ((∀ B∈T\X,B.map u∈design F) ↔ ∀ B∈design E,B.map u∈design F) := by
  classical
  obtain ⟨A,sub,size,test⟩ := fixed_certificate.{v} E q order large square
  have bc := (prescribed_circle_tests.{v} E q order large square ∞).2.1
  have small (j : ℕ) (hj : j<r) : j*A.card^2<(design E).card := by
    rw [size,bc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show j≤r-1 by omega)) room
  have inj (g : GL (Fin 2) K) : Function.Injective (move g) := fun B C eq ↦
    (move_cancel g B).symm.trans ((congrArg (move g⁻¹) eq).trans (move_cancel g C))
  obtain ⟨T,ht,sz,many⟩ := pack_tests (design E) move (circle_balance E) (moved_member E) inj sub r small
  refine ⟨T,ht,sz.trans (congrArg (r*·) size),?_⟩
  intro L _ _ _ F _ u
  have lower (bad : (failed E F u).Nonempty) : r≤(T∩failed E F u).card :=
    many _ (hits_every_translate E F sub (test F) u bad)
  refine ⟨lower,?_⟩
  intro X xr
  refine ⟨?_,fun h B hb ↦ h B (ht (mem_sdiff.mp hb).1)⟩
  intro passes B hB
  by_contra miss
  have bad : (failed E F u).Nonempty := ⟨B,mem_filter.mpr ⟨hB,miss⟩⟩
  have cover : T∩failed E F u⊆X := by
    intro C hc
    obtain ⟨ct,cf⟩ := mem_inter.mp hc
    by_contra cx
    exact (mem_filter.mp cf).2 (passes C (mem_sdiff.mpr ⟨ct,cx⟩))
  exact (Nat.not_le_of_lt xr) ((lower bad).trans (card_le_card cover))

end Erdos722.CircleTestDistance

#print axioms Erdos722.CircleTestDistance.robust_circle_tests
