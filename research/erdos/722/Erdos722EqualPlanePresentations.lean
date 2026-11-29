import Erdos722PlaneAnnihilatorMasks
import Erdos722OrderedQuotientFrames

/-! # Comparing binary plane quotients by kernels and by the three dual characters -/
namespace Erdos722.PlaneSpectrum
open Finset FourPoint IndexTwoMotions IndexFourMotions QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
open scoped Classical
noncomputable section

theorem joint_iff_ker {d : ℕ} (g : Gauge d) (P Q : Datum d →+ Fibre) :
    jointCut g P=jointCut g Q ↔ P.ker=Q.ker := by
  refine ⟨fun eq => SetLike.ext (equal_kernel g eq),fun eq => ?_⟩
  have h (v : Datum d) : P v=0 ↔ Q v=0 := SetLike.ext_iff.mp eq v
  ext p
  change (∃ v,P v=0 ∧ _=p) ↔ ∃ v,Q v=0 ∧ _=p
  simp only [h]

variable {X : Type*} [AddCommGroup X]

theorem quotient_index (P : X →+ Fibre) : P.ker.index=4 ↔ Function.Surjective P := by
  rw [AddSubgroup.index_ker,←AddMonoidHom.range_eq_top,←AddSubgroup.card_eq_iff_eq_top]
  simp [Fibre]

theorem same_index_kernel [Finite X] {P Q : X →+ Fibre} (p : Function.Surjective P)
    (q : Function.Surjective Q) (sub : P.ker≤Q.ker) : P.ker=Q.ker := by
  apply AddSubgroup.eq_of_le_of_card_ge sub
  have a := P.ker.card_mul_index
  have b := Q.ker.card_mul_index
  rw [(quotient_index P).mpr p] at a
  rw [(quotient_index Q).mpr q] at b
  omega

variable {d : ℕ}
theorem pair_presents (g : Gauge d) {m n r s : Datum d} (mn : (m,n)∈masks d)
    (rs : (r,s)∈masks d) : jointCut g (twoForms (r,s))=jointCut g (twoForms (m,n)) ↔
    r∈duals m n ∧ s∈duals m n := by
  obtain ⟨rn,sn,_⟩ := (masks_spec _).mp rs
  have a := (forms_onto _).mpr mn
  have b := (forms_onto _).mpr rs
  have R := mask_annihilator m n r a rn
  have S := mask_annihilator m n s a sn
  rw [joint_iff_ker,eq_comm]
  constructor
  · intro h
    have eq (x : Datum d) : pairForm m n x=0 ↔ pairForm r s x=0 := SetLike.ext_iff.mp h x
    exact ⟨R.mp (fun x z => congrArg Prod.fst ((eq x).mp z)),S.mp (fun x z => congrArg Prod.snd ((eq x).mp z))⟩
  · rintro ⟨u,v⟩
    exact same_index_kernel a b (fun x z => Prod.ext (R.mpr u x z) (S.mpr v x z))

#print axioms pair_presents
end
end Erdos722.PlaneSpectrum