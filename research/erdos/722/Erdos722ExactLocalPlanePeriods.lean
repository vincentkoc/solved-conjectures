import Erdos722PrescribedLatinDefects

/-! # Exact criterion for a specified codimension-two period kernel of a Latin cube -/
namespace Erdos722.PlaneSpectrum
open FourPoint IndexTwoMotions LatinFillings
open scoped Classical
noncomputable section

def LocalCut (P : Word →+ Fibre) : Prop :=
  (∃ L : Fibre →+ Fibre,Function.Injective L ∧
    ∀ (j : Fin 3) (v : Fibre),L (P (Pi.single j v))=v → v=0) ∨
  ∃ v : Fibre,v≠0 ∧ ∀ j : Fin 3,P (Pi.single j v)=0

theorem necessary_cut (q : Quasigroup) (P : Word →+ Fibre) (onto : Function.Surjective P)
    (cut : ∀ x,Period q x ↔ P x=0) : LocalCut P := by
  rcases linear_or_common q P onto (fun x => (cut x).mpr) with ⟨L,eq⟩|common
  · left
    have zero (v : Fibre) (hv : L v=0) : v=0 := by
      obtain ⟨x,rfl⟩ := onto v
      apply (cut x).mp
      intro t
      rw [eq (t+x),eq t,map_add,map_add,hv,add_zero]
    have inj : Function.Injective L := fun x y h => sub_eq_zero.mp (zero (x-y) (by rw [map_sub,h,sub_self]))
    refine ⟨L,inj,fun j v hv => ?_⟩
    have h := eq (Pi.single j v)
    change value q (Pi.single j v)+total (Pi.single j v)=defect q 0+L (P (Pi.single j v)) at h
    rw [total_single,hv,show defect q 0=value q 0 by simp [defect,total]] at h
    exact axis_injective_at q 0 j (by simpa only [zero_add] using add_right_cancel h)
  · exact Or.inr common

theorem linear_cube (P : Word →+ Fibre) (L : Fibre →+ Fibre) (inj : Function.Injective L)
    (axis : ∀ (j : Fin 3) (v : Fibre),L (P (Pi.single j v))=v → v=0) :
    ∃ q : Quasigroup,∀ x,Period q x ↔ P x=0 := by
  obtain ⟨q,eq⟩ := realize_defect (fun x => L (P x)) (fun x j v h => axis j v (by simpa only [map_add,add_right_inj] using h))
  refine ⟨q,fun x => ⟨fun h => ?_,fun z t => by simp only [eq,map_add,z,add_zero]⟩⟩
  have at0 := h 0
  simp only [zero_add,eq,map_zero] at at0
  exact inj (at0.trans L.map_zero.symm)

/-- A defect supported on a single quotient coset realizes the common-direction case.
Evaluating a candidate period at zero already detects every translation outside the kernel. -/
theorem common_cube (P : Word →+ Fibre) {w : Fibre} (nz : w≠0) (blind : ∀ j : Fin 3,P (Pi.single j w)=0) :
    ∃ q : Quasigroup,∀ x,Period q x ↔ P x=0 := by
  let D (x : Word) := if P x=0 then w else 0
  have ax (x : Word) (j : Fin 3) (v : Fibre) (eq : D (x+Pi.single j v)=D x+v) : v=0 := by
    by_cases off : P (Pi.single j v)=0
    · have same : D (x+Pi.single j v)=D x := by simp only [D,map_add,off,add_zero]
      exact add_eq_left.mp (same.symm.trans eq).symm
    · have vw : v≠w := fun e => off (e ▸ blind j)
      dsimp only [D] at eq
      split_ifs at eq with a b b
      · exact add_eq_left.mp eq.symm
      · exact (vw (by simpa using eq.symm)).elim
      · exact (vw (add_left_cancel (eq.symm.trans (fibre_double w).symm))).elim
      · simpa using eq.symm
  obtain ⟨q,eq⟩ := realize_defect D ax
  refine ⟨q,fun x => ⟨fun h => ?_,fun z t => by simp only [eq,D,map_add,z,add_zero]⟩⟩
  have v := h 0
  by_contra ne
  exact nz (by simpa [eq,D,ne] using v.symm)

/-- The alternative is necessary and sufficient, with equality of the actual period subgroup. -/
theorem local_cut_iff (P : Word →+ Fibre) (onto : Function.Surjective P) :
    (∃ q : Quasigroup,∀ x,Period q x ↔ P x=0) ↔ LocalCut P := by
  constructor
  · rintro ⟨q,cut⟩
    exact necessary_cut q P onto cut
  · rintro (⟨L,inj,ax⟩|⟨w,nz,blind⟩)
    · exact linear_cube P L inj ax
    · exact common_cube P nz blind

#print axioms local_cut_iff
end
end Erdos722.PlaneSpectrum
