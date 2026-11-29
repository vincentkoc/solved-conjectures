import Erdos722NecessaryMotionCharacter
import Erdos722TwoCharacterLocalLine
import Erdos722BinaryScalarProbes

/-! # Four independent binary rows prevent a common index-four motion subgroup -/
namespace Erdos722.IndexFourMotions
open Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions EditSpectrum IndexTwoMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem direction_onto (L : Datum d →+ Fibre) (rows : IndependentRows L) {w : Fibre} (nz : w≠0) :
    Function.Surjective (L.comp (liftScalar w)) := by
  intro y
  have cases : ∀ w : Fibre,w≠0 → w=(1,0) ∨ w=(0,1) ∨ w=(1,1) := by decide +kernel
  rcases cases w nz with rfl|rfl|rfl
  · obtain ⟨z,h⟩ := rows (y,0)
    exact ⟨z,congrArg Prod.fst h⟩
  · obtain ⟨z,h⟩ := rows (0,y)
    exact ⟨z,congrArg Prod.snd h⟩
  · obtain ⟨z,h⟩ := rows (y,0)
    have a : L (liftScalar (1,0) z)=y := congrArg Prod.fst h
    have b : L (liftScalar (0,1) z)=0 := congrArg Prod.snd h
    refine ⟨z,?_⟩
    change L (liftScalar (1,1) z)=y
    have eq : liftScalar (1,1) z=liftScalar (1,0) z+liftScalar (0,1) z := by
      funext i
      exact (show ((1,1):Fibre)=(1,0)+(0,1) by decide) ▸ smul_add (z i) (1,0) (0,1)
    rw [eq,map_add,a,b,add_zero]

def bitCharacter (c : Fibre) : Fibre →+ ZMod 2 where
  toFun := dot c
  map_zero' := by simp [dot]
  map_add' x y := by simp [dot,mul_add];ring

theorem independent_exclusion (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (L : Datum d →+ Fibre) (rows : IndependentRows L) (b : AllFillings d) :
    ¬(∀ v,field g v∈motionGroup hd b ↔ L v=0) := by
  intro cut
  obtain ⟨z,zv⟩ := direction_onto L rows (w:=(1,0)) (by decide) (1,0)
  have nz : L (liftScalar (1,0) z)≠0 := by change L (liftScalar (1,0) z)=(1,0) at zv;rw [zv];decide
  obtain ⟨B,bad⟩ := Classical.not_forall.mp (fun ok => nz ((cut _).mp ((field_preserves hd g u b _).mpr ok)))
  let q := gaugePull g B (b B)
  have inside : L.ker≤(periods q).comap (restriction B) := fun x hx =>
    (field_preserves hd g u b x).mp ((cut x).mpr hx) B
  obtain ⟨v,blind,visible⟩ := blind_at_block L rows B
  obtain ⟨c,cn,localCut⟩ := local_line L (restriction B) q inside bad blind visible
  let χ := (bitCharacter c).comp L
  obtain ⟨ψ,read,period,active⟩ := descend (restriction B) (restriction_onto B) χ q
    (fun x hx => (localCut x).mpr hx) bad
  obtain ⟨w,wn,zeros⟩ := common_line active period
  have pairs : ∀ c : Fibre,c≠0 → ∃ y : Fibre,dot c y≠0 := by decide +kernel
  obtain ⟨y,seen⟩ := pairs c cn
  obtain ⟨s,hit⟩ := direction_onto L rows wn y
  apply seen
  change L (liftScalar w s)=y at hit
  rw [←hit]
  change χ (liftScalar w s)=0
  rw [←read]
  apply axis_kernel zeros
  intro j
  rw [restrict_scalar]
  rcases (show ∀ t : ZMod 2,t=0 ∨ t=1 by decide) (scalarRead B s j) with h|h <;> simp [h]

#print axioms direction_onto
#print axioms independent_exclusion
end
end Erdos722.IndexFourMotions
