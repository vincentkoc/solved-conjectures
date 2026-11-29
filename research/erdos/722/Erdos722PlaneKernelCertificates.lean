import Erdos722ExactLocalPlanePeriods
import Erdos722TwoBlockKernelCompression
import Erdos722FourRowExclusion

/-! # One-block and two-block certificates for a prescribed common period kernel -/
namespace Erdos722.PlaneSpectrum
open FourPoint IndexTwoMotions IndexFourMotions LatinFillings
open scoped Classical
noncomputable section
variable {X I : Type*} [AddCommGroup X]

def BlindLine (ψ : Word →+ ZMod 2) := ∃ w : Fibre,w≠0 ∧ ∀ j : Fin 3,ψ (Pi.single j w)=0

def Certificate (R : I → X →+ Word) (L : X →+ Fibre) :=
  (∃ i,∃ P : Word →+ Fibre,Function.Surjective P ∧ LocalCut P ∧ ∀ x,P (R i x)=L x) ∨
  ∃ i j : I,i≠j ∧ ∃ ψ χ : Word →+ ZMod 2,BlindLine ψ ∧ BlindLine χ ∧
    ∀ x,L x=0 ↔ ψ (R i x)=0 ∧ χ (R j x)=0

private theorem descend_full (L : X →+ Fibre) (sur : Function.Surjective L) (R : X →+ Word)
    (onto : Function.Surjective R) (q : Quasigroup) (cut : ∀ x,Period q (R x) ↔ L x=0) :
    ∃ P : Word →+ Fibre,Function.Surjective P ∧ LocalCut P ∧ ∀ x,P (R x)=L x := by
  have sub : R.ker≤L.ker := by
    intro x hx
    apply (cut x).mp
    rw [show R x=0 from hx]
    exact (periods q).zero_mem
  let P := R.liftOfSurjective onto ⟨L,sub⟩
  have agree (x : X) : P (R x)=L x := R.liftOfRightInverse_comp_apply _ _ _ _
  have surP : Function.Surjective P := fun y => by
    obtain ⟨x,rfl⟩ := sur y
    exact ⟨R x,agree x⟩
  refine ⟨P,surP,necessary_cut q P surP ?_,agree⟩
  intro w
  obtain ⟨x,rfl⟩ := onto w
  rw [agree,cut]

private theorem descend_line_at (L : X →+ Fibre) (sur : Function.Surjective L) (R : X →+ Word)
    (onto : Function.Surjective R) (q : Quasigroup) {c : Fibre} (cn : c≠0)
    (eq : ∀ x,Period q (R x) ↔ dot c (L x)=0) :
    ∃ ψ : Word →+ ZMod 2,BlindLine ψ ∧ ∀ x,Period q (R x) ↔ ψ (R x)=0 := by
  obtain ⟨y,hy⟩ := (by decide +kernel : ∀ c : Fibre,c≠0 → ∃ y,dot c y≠0) c cn
  obtain ⟨z,rfl⟩ := sur y
  let χ := (bitCharacter c).comp L
  obtain ⟨ψ,_,cut,active⟩ := descend R onto χ q (fun x h => (eq x).mpr h) (fun h => hy ((eq z).mp h))
  exact ⟨ψ,common_line active cut,fun x => cut _⟩

theorem necessary_certificate (R : I → X →+ Word) (onto : ∀ i,Function.Surjective (R i))
    (L : X →+ Fibre) (sur : Function.Surjective L) (q : I → Quasigroup)
    (cut : ∀ x,(∀ i,Period (q i) (R i x)) ↔ L x=0) : Certificate R L := by
  let T (i : I) := (periods (q i)).comap (R i)
  rcases compress L sur T cut with ⟨i,eq⟩|⟨i,j,ne,c,e,cn,en,_,atI,atJ,pair⟩
  · exact Or.inl ⟨i,descend_full L sur (R i) (onto i) _ eq⟩
  · obtain ⟨ψ,pb,ai⟩ := descend_line_at L sur (R i) (onto i) _ cn atI
    obtain ⟨χ,cb,aj⟩ := descend_line_at L sur (R j) (onto j) _ en atJ
    exact Or.inr ⟨i,j,ne,ψ,χ,pb,cb,fun x => (pair x).trans ((ai x).and (aj x))⟩

private theorem neutral_cube : ∃ q : Quasigroup,∀ v,Period q v := by
  obtain ⟨q,h⟩ := realize_defect (fun _ => 0) (fun _ _ v eq => by simpa using eq.symm)
  exact ⟨q,fun v x => by rw [h,h]⟩

theorem sufficient_certificate (R : I → X →+ Word) (L : X →+ Fibre) (C : Certificate R L) :
    ∃ q : I → Quasigroup,∀ x,(∀ i,Period (q i) (R i x)) ↔ L x=0 := by
  classical
  obtain ⟨o,flat⟩ := neutral_cube
  rcases C with ⟨i,P,sur,ok,eq⟩|⟨i,j,ne,ψ,χ,⟨v,vn,vb⟩,⟨w,wn,wb⟩,pair⟩
  · obtain ⟨a,cut⟩ := (local_cut_iff P sur).mpr ok
    refine ⟨fun t => if t=i then a else o,fun x => ⟨fun U => ?_,fun z t => ?_⟩⟩
    · rw [←eq x]
      exact (cut _).mp (by simpa using U i)
    · change Period (if t=i then a else o) _
      split_ifs with same
      · subst t;exact (cut _).mpr ((eq x).trans z)
      · exact flat _
  · obtain ⟨a,ac⟩ := realize_character vn ψ vb
    obtain ⟨b,bc⟩ := realize_character wn χ wb
    refine ⟨fun t => if t=i then a else if t=j then b else o,fun x => ⟨fun U => ?_,fun z t => ?_⟩⟩
    · exact (pair x).mpr ⟨(ac _).mp (by simpa using U i),(bc _).mp (by simpa [ne.symm] using U j)⟩
    · change Period (if t=i then a else if t=j then b else o) _
      split_ifs with h h
      · subst t;exact (ac _).mpr ((pair x).mp z).1
      · subst t;exact (bc _).mpr ((pair x).mp z).2
      · exact flat _

#print axioms necessary_certificate
#print axioms sufficient_certificate
end
end Erdos722.PlaneSpectrum
