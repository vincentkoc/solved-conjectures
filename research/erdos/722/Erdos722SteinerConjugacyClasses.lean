import Erdos722ConjugacyWeightCoordinates

/-! # Unmarked permutation conjugacy classes of the attainable Steiner point groups -/
namespace Erdos722.ConjugacyCensus
open Equiv FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  SlopeCensus MotionNormalizer
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def code (z : Coordinates d) : Slice d := Classical.choose (stamp_surjects z)

theorem stamp_code (z : Coordinates d) : stamp (code z).1=signature (allRows d z).1 := Classical.choose_spec (stamp_surjects z)

theorem code_surjective (d : ℕ) : Function.Surjective (code (d:=d)) := by
  intro p
  obtain ⟨z,h⟩ := stamp_realized p
  exact ⟨z,stamp_injective ((stamp_code z).trans h)⟩

def groupCode (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (H : Attainable hd g u) : Slice d :=
  code ((labelledGroups hd g u).symm H)

theorem groupCode_iff (hd : 3≤d) (g g' : Gauge d) (u u' : BlockOffsets (cubeRule d))
    (H : Attainable hd g u) (K : Attainable hd g' u') :
    groupCode hd g u H=groupCode hd g' u' K ↔ ∃ e : Perm (Fin (4*2^d)),Conjugates e H.1 K.1 := by
  obtain ⟨z,rfl⟩ := (labelledGroups hd g u).surjective H
  obtain ⟨z',rfl⟩ := (labelledGroups hd g' u').surjective K
  rw [groupCode,groupCode,Equiv.symm_apply_apply,Equiv.symm_apply_apply,full_point_conjugacy,←signature_iff,
    ←stamp_code,←stamp_code]
  exact ⟨fun h => congrArg (fun p : Slice d => stamp p.1) h,fun e => stamp_injective (d:=d) (a₁:=code z) (a₂:=code z') e⟩

def groupConjugacy (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    Setoid (Attainable hd g u) := Setoid.ker (groupCode hd g u)

theorem relates_iff (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (H K : Attainable hd g u) :
    (groupConjugacy hd g u).r H K ↔ ∃ e : Perm (Fin (4*2^d)),Conjugates e H.1 K.1 :=
  groupCode_iff hd g g u u H K

def conjugacyClasses (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    Quotient (groupConjugacy hd g u) ≃ Slice d :=
  Setoid.quotientKerEquivOfSurjective _ ((code_surjective d).comp (labelledGroups hd g u).symm.surjective)

#print axioms groupCode_iff
#print axioms relates_iff
#print axioms conjugacyClasses
end
end Erdos722.ConjugacyCensus
