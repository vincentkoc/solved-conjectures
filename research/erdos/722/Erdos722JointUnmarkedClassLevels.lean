import Erdos722UnmarkedCoreTails
import Erdos722UniformRankLevelError

/-! # Uniform integer remainder for the joint unmarked core and residual rank count -/
namespace Erdos722.UnmarkedClassLaw
open FourPoint QuadCompletion QuadSwitch LatinFillings MaximalMotions
  SlopeCensus ConjugacyCensus ConjugacyMultiplicity
noncomputable section
attribute [local instance] cubeOrder cubeDec

def levelSize (d k s : ℕ) := if k≤d then Nat.card (Level k (d-k) s) else 0

abbrev ClassLevel {d : ℕ} (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (k s : ℕ) :=
  {q : Quotient (groupConjugacy hd g u) //
    ((conjugacyClasses hd g u) q).1.core=k ∧ axisSum ((conjugacyClasses hd g u) q).1=s}

theorem actual_level {d : ℕ} (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (k s : ℕ) :
    Nat.card (ClassLevel hd g u k s)=levelSize d k s := by
  by_cases fit : k≤d
  · obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le fit
    rw [levelSize,if_pos fit,show k+N-k=N by omega]
    exact Nat.card_congr (Equiv.subtypeEquiv (conjugacyClasses hd g u) fun _ => Iff.rfl)
  · let : IsEmpty (ClassLevel hd g u k s) := ⟨fun q => fit (q.2.1 ▸ code_core_le _)⟩
    simp [levelSize,fit,Nat.card_of_isEmpty]

theorem joint_error (d k s : ℕ) :
    (residual (d-k) s)^3≤108*levelSize d k s+errorAllowance d ∧
      108*levelSize d k s≤(residual (d-k) s)^3+errorAllowance d := by
  unfold levelSize
  split_ifs with fit
  · rw [level_card]
    split_ifs with ok
    · exact partition_error (n:=ConjugacyMultiplicity.residual (d-k) s) (d:=d) (by dsimp [ConjugacyMultiplicity.residual];omega)
    · have hz : residual (d-k) s=0 := by dsimp [ConjugacyMultiplicity.residual];omega
      simp [hz]
  · have hz : residual (d-k) s=0 := by dsimp [ConjugacyMultiplicity.residual];omega
    simp [hz]

#print axioms actual_level
#print axioms joint_error
end
end Erdos722.UnmarkedClassLaw
