import Erdos722FlatBlockProfile
import Erdos722FixedBlockWeights

/-! # Fixed labelled fillings for each size of affine zero set -/
namespace Erdos722.PathTransport
open Finset QuadCompletion FourPoint FourSymbolTranslations BinaryFlats
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

def fixedMass (n m : ℕ) := 55296^fourInside m * 5760^twoInside n m *
  768^oneInside n m * 1536^noneInside n m

private theorem product_profile {I : Type*} [Fintype I] [DecidableEq I] {H : Finset (Finset I)}
    (design : H.IsBlockDesign 3 4) (C : Finset I) :
    (∏ B : H, fixedAtWeight (B.val\C).card) =
      ∏ j∈range 5, fixedAtWeight (4-j) ^ meets H C j := by
  let f (j : ℕ) := fixedAtWeight (4-j)
  have cap (B : Finset I) (hb : B∈H) : (B∩C).card∈range 5 :=
    mem_range.mpr ((card_le_card inter_subset_left).trans_lt (by rw [design.1 B hb];decide))
  calc
    _=∏ B∈H, fixedAtWeight (B\C).card := prod_attach H _
    _=∏ B∈H, f (B∩C).card := by
      apply prod_congr rfl
      intro B hb
      have whole := design.1 B hb
      have total := card_sdiff_add_card_inter B C
      have eq : (B\C).card=4-(B∩C).card := by omega
      exact congrArg fixedAtWeight eq
    _=∏ j∈range 5, ∏ _B∈H.filter (fun B => (B∩C).card=j), f j :=
      (prod_fiberwise_of_maps_to' cap f).symm
    _=_ := by simp only [prod_const,meets,f]

private theorem eval_profile (g : ℕ → ℕ) {n m : ℕ} (a4 : g 4=fourInside m) (a3 : g 3=0)
    (a2 : g 2=twoInside n m) (a1 : g 1=oneInside n m) (a0 : g 0=noneInside n m) :
    (∏ j∈range 5, fixedAtWeight (4-j)^g j)=fixedMass n m := by
  simp only [prod_range_succ,prod_range_zero,one_mul]
  change 1536^g 0*768^g 1*5760^g 2*0^g 3*55296^g 4=_
  rw [a0,a1,a2,a3,a4,pow_zero,mul_one]
  unfold fixedMass
  ac_rfl

/-- Each affine zero set of size m contributes the same product of the four
positive local fixed-cube counts. -/
theorem flat_mass {d : ℕ} {C : Finset (Cube d)} (law : Closed C) :
    flatProduct C=fixedMass (2^d) C.card := by
  obtain ⟨a4,a3,a2,a1,a0⟩ := intersection_numbers law
  exact (product_profile (cubeRule d).isBlockDesign C).trans (eval_profile _ a4 a3 a2 a1 a0)

#print axioms fixedMass
#print axioms flat_mass
end
end Erdos722.PathTransport
