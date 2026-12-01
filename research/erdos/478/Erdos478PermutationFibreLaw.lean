import Erdos478SolvableParityFibres
import Erdos478ConditionedFibreAverages

/-! Conditioning on a solvable image gives the uniform distribution on the
permutation tuples with a compatible signature. -/
namespace Erdos478.ParityResolved
open Equiv Finset FrobeniusCounts LowGapAction
open scoped Classical
noncomputable section

variable {G Q B : Type*} [Group G] [Group Q] [Group B]

def imageOnKernel (ρ : G →* Q) (χ : G →* B) : χ.ker →* χ.ker.map ρ where
  toFun k := ⟨ρ k.val,⟨k.val,k.prop,rfl⟩⟩
  map_one' := Subtype.ext (ρ.map_one)
  map_mul' a b := Subtype.ext (ρ.map_mul a.val b.val)

theorem imageOnKernel_onto (ρ : G →* Q) (χ : G →* B) : Function.Surjective (imageOnKernel ρ χ) := by
  rintro ⟨x,g,hg,rfl⟩
  exact ⟨⟨g,hg⟩,rfl⟩

def cosetLabelEquiv (H : Subgroup Q) (u : Q) : H ≃ {q : Q // q*u⁻¹∈H} where
  toFun h := ⟨h.val*u,by simp⟩
  invFun q := ⟨q.val*u⁻¹,q.prop⟩
  left_inv h := Subtype.ext (mul_inv_cancel_right _ _)
  right_inv q := Subtype.ext (inv_mul_cancel_right _ _)

variable {I : Type*} [Fintype I] {Y : I → Type*} [∀ i,Fintype (Y i)] [∀ i,DecidableEq (Y i)]
variable [Group.IsSolvable B] (ρ : G →* ((i : I) → Perm (Y i))) (χ : G →* B)

abbrev admissibleRows (u : G) := {π : (i : I) → Perm (Y i) //
  signature Y π*(signature Y (ρ u))⁻¹∈allowedSignSubgroup ρ χ}

theorem compatible_iff (onto : Function.Surjective ρ) (five : ∀ i,5≤Nat.card (Y i))
    (u : G) (π : (i : I) → Perm (Y i)) :
    π*(ρ u)⁻¹∈χ.ker.map ρ ↔ signature Y π*(signature Y (ρ u))⁻¹∈allowedSignSubgroup ρ χ := by
  rw [←matched_sign_lift ρ onto χ five u π]
  constructor
  · rintro ⟨g,hg,hπ⟩
    exact ⟨g*u,by rw [map_mul,show χ g=1 from hg,one_mul],by rw [map_mul,hπ,inv_mul_cancel_right]⟩
  · rintro ⟨g,hg,rfl⟩
    exact ⟨g*u⁻¹,by change χ (g*u⁻¹)=1; rw [map_mul,map_inv,hg,mul_inv_cancel],by simp⟩

theorem permutation_fibre_law [Fintype G] (onto : Function.Surjective ρ) (five : ∀ i,5≤Nat.card (Y i))
    (u : G) (w : ((i : I) → Perm (Y i)) → ℝ) :
    uniform G (fun g ↦ if χ g=χ u then w (ρ g) else 0)/
      uniform G (fun g ↦ if χ g=χ u then 1 else 0)=uniform (admissibleRows ρ χ u) (fun q ↦ w q.val) := by
  rw [kernel_mean χ u (fun g ↦ w (ρ g))]
  let H := χ.ker.map ρ
  let e : H ≃ admissibleRows ρ χ u := (cosetLabelEquiv H (ρ u)).trans
    (Equiv.subtypeEquivRight (compatible_iff ρ χ onto five u))
  calc
    _ = uniform H (fun h ↦ w (h.val*ρ u)) := by
      simp_rw [map_mul]
      exact quotient_mean (imageOnKernel ρ χ) (imageOnKernel_onto ρ χ) (fun h ↦ w (h.val*ρ u))
    _ = _ := uniform_equivalence e (fun q ↦ w q.val)

#print axioms imageOnKernel
#print axioms imageOnKernel_onto
#print axioms cosetLabelEquiv
#print axioms admissibleRows
#print axioms compatible_iff
#print axioms permutation_fibre_law
end
end Erdos478.ParityResolved
