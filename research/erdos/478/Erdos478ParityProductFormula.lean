import Erdos478PermutationFibreLaw
import Erdos478EqualFibreMixtures
import Erdos478CosetRencontresAtoms

/-! Exact conditional distributions for a full product of symmetric groups. -/
namespace Erdos478.ParityResolved
open Equiv Finset FrobeniusCounts Function DiscriminantCharacters LowGapAction
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {k : I → ℕ}
variable {G B : Type*} [Group G] [Fintype G] [Group B] [Group.IsSolvable B]
variable (ρ : G →* ((i : I) → Perm (Fin (k i)))) (χ : G →* B)

abbrev signCoset (W : Subgroup (I → ℤˣ)) (z : I → ℤˣ) :=
  {u : I → ℤˣ // u*z⁻¹∈W}

def parityMean (W : Subgroup (I → ℤˣ)) (z : I → ℤˣ) (w : ((i : I) → Perm (Fin (k i))) → ℝ) : ℝ :=
  uniform (signCoset W z) (fun s ↦ uniform (signRows (fun i ↦ Fin (k i)) s.val)
    (fun π ↦ w (fun i ↦ (π i).val)))

theorem permutation_mixture (onto : Surjective ρ) (five : ∀ i,5≤k i) (u : G)
    (w : ((i : I) → Perm (Fin (k i))) → ℝ) :
    uniform G (fun g ↦ if χ g=χ u then w (ρ g) else 0)/
      uniform G (fun g ↦ if χ g=χ u then 1 else 0)=
      parityMean (allowedSignSubgroup ρ χ) (signature (fun i ↦ Fin (k i)) (ρ u)) w := by
  let Y (i : I) := Fin (k i)
  have large (i : I) : 5≤Nat.card (Y i) := by simpa [Y] using five i
  let (i : I) : Nontrivial (Fin (k i)) := Fin.nontrivial_iff_two_le.mpr ((by decide : 2≤5).trans (five i))
  rw [permutation_fibre_law ρ χ onto large u]
  exact sign_mixture (Y:=fun i ↦ Fin (k i))
    (fun s ↦ s*(signature Y (ρ u))⁻¹∈allowedSignSubgroup ρ χ) w

theorem rectangle_by_sign (two : ∀ i,2≤k i) (b : I → ℕ) (fit : ∀ i,b i≤k i)
    (W : Subgroup (I → ℤˣ)) (z : I → ℤˣ) :
    parityMean (k:=k) W z (fun π ↦ if ∀ i, pointCount (π i)=b i then 1 else 0)=
      uniform (signCoset W z) (fun s ↦ ∏ i,parityAtom (k i) (b i) (s.val i)) := by
  unfold parityMean
  congr 1
  funext s
  change uniform (signRows (fun i ↦ Fin (k i)) s.val) (fun π ↦ if ∀ i,pointCount (π i).val=b i then (1:ℝ) else 0)=_
  have event (π : signRows (fun i ↦ Fin (k i)) s.val) := all_indicator (fun i ↦ pointCount (π i).val=b i)
  trans uniform (signRows (fun i ↦ Fin (k i)) s.val)
      (fun π ↦ ∏ i, if pointCount (π i).val=b i then (1:ℝ) else 0)
  · apply congrArg (uniform _)
    funext π
    convert! event π using 1 <;> congr!
  exact (uniform_pi (fun i ↦ {π : Perm (Fin (k i)) // Perm.sign π=s.val i})
    (fun i π ↦ if pointCount π.val=b i then 1 else 0)).trans
    (prod_congr rfl (fun i _ ↦ sign_atom (k i) (b i) (s.val i) (two i) (fit i)))

#print axioms signCoset
#print axioms parityMean
#print axioms permutation_mixture
#print axioms rectangle_by_sign
end
end Erdos478.ParityResolved
