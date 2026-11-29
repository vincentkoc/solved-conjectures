import Erdos722SteinerUnmarkedPointGroups

/-! # Distinct full point groups with the same order, centralizer order and least edit distance -/
namespace Erdos722.SteinerConjugacy
open Equiv Module Finset FourPoint QuadCompletion QuadSwitch LatinFillings MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance PathTransport ThreeColourRows SlopeCensus MotionNormalizer ConjugacyCensus
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def editSizes (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (H : Attainable hd g u) : Set ℕ :=
  {n | ∃ b : AllFillings d,(changed (cosets g u) b).card=n ∧ automorphisms (design d hd b)=H.1}

theorem equal_statistics_family (hd : 3≤d) {m : ℕ} (fits : 3*m≤d)
    (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    ∃ H : Fin (m+1) → Attainable hd g u,
      (∀ i, Nat.card (H i).1*2^(3*m)=4^(d+1) ∧
        Nat.card (Subgroup.centralizer ((H i).1 : Set (Perm (Fin (4*2^d)))))=4^(2^d) ∧
        IsLeast (editSizes hd g u (H i)) (3*((m+1)/2))) ∧
      ∀ i j, (∃ e : Perm (Fin (4*2^d)),Conjugates e (H i).1 (H j).1) ↔ i=j := by
  have existsCoord (i : Fin (m+1)) : ∃ z : Coordinates d,key z=(0,m,m,m,i.val) :=
    realizes_key (by have := i.isLt;omega)
  choose z keyEq using existsCoord
  let H (i : Fin (m+1)) := labelledGroups hd g u (z i)
  refine ⟨H,fun i => ?_,fun i j => ⟨fun conj => ?_,fun eq => ?_⟩⟩
  · let W := (allRows d (z i)).1
    have geo := profile_geometry (z i)
    rw [keyEq] at geo
    have rk : finrank F W=3*m := geo.1.trans (by dsimp [rankKey];omega)
    have cost : rowCost W=3*((m+1)/2) := geo.2.trans (by dsimp [costKey];omega)
    have k : dim (z i).1=0 := congrArg Prod.fst (keyEq i)
    have index : (H i).1.relIndex (automorphisms (design d hd (cosets g u)))=2^(3*m) := by
      dsimp only [H]
      rw [labelled_group,row_relative_index,rk]
    have mass := Subgroup.relIndex_mul_relIndex (⊥ : Subgroup (Perm (Fin (4*2^d)))) (H i).1
      (automorphisms (design d hd (cosets g u))) bot_le (H i).2.1
    rw [Subgroup.relIndex_bot_left,Subgroup.relIndex_bot_left,index,coset_group_order] at mass
    refine ⟨mass,?_,?_⟩
    · dsimp only [H]
      rw [attainable_centralizer,k];simp [centralOrder]
    · change IsLeast {n | ∃ b : AllFillings d,(changed (cosets g u) b).card=n ∧
        automorphisms (design d hd b)=(H i).1} _
      dsimp only [H]
      rw [labelled_group,←cost]
      exact (ThreeColourRows.exact_row_distance hd g u (allRows d (z i)).2).1
  · have eq := (signature_iff ..).mpr ((full_point_conjugacy hd g g u u (z i) (z j)).mp conj)
    rw [signature_of_key (z i) (keyEq i),signature_of_key (z j) (keyEq j)] at eq
    have sums := congrArg (fun s : Signature => s.2.1) eq
    change 0+(m+m+m-i.val)=0+(m+m+m-j.val) at sums
    apply Fin.ext
    have := i.isLt
    have := j.isLt
    omega
  · subst j
    exact ⟨1,fun n => by simp⟩

#print axioms equal_statistics_family
end
end Erdos722.SteinerConjugacy
