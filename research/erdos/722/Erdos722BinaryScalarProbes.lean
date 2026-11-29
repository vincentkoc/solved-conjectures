import Erdos722AffineBlockRestriction

/-! # Scalar probes for a pair of binary motion characters -/
namespace Erdos722.IndexFourMotions
open Finset QuadCompletion QuadSwitch LatinFillings PathTransport FourPoint MaximalMotions EditSpectrum IndexTwoMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

abbrev Scalars (d : ℕ) := Option (Fin d) → ZMod 2

/-- Evaluate the same scalar field with a fixed fibre direction at every basis point. -/
def liftScalar (w : Fibre) : Scalars d →+ Datum d where
  toFun z i := z i • w
  map_zero' := by ext i <;> simp
  map_add' x y := by funext i;exact add_smul (x i) (y i) w

def rowMap (L : Datum d →+ Fibre) : Scalars d →+ Fibre×Fibre :=
  (L.comp (liftScalar (1,0))).prod (L.comp (liftScalar (0,1)))

/-- The projections form the four rows of the pair of binary characters. -/
def IndependentRows (L : Datum d →+ Fibre) := Function.Surjective (rowMap L)

def scalarRead (B : Block d) : Scalars d →+ (Fin 3 → ZMod 2) where
  toFun z j := ∑ i,bit i (siteOrder d B j.castSucc).val * z i
  map_zero' := by funext j;simp
  map_add' a b := by funext j;simp [mul_add,sum_add_distrib]

theorem restrict_scalar (B : Block d) (z : Scalars d) (w : Fibre) (j : Fin 3) :
    restriction B (liftScalar w z) j=scalarRead B z j • w := by
  change (∑ i,bit i (siteOrder d B j.castSucc).val • (z i • w))=
    (∑ i,bit i (siteOrder d B j.castSucc).val * z i) • w
  simp only [Finset.sum_smul,smul_smul]

/-- More independent output values than observations forces a nonzero output over observation zero. -/
theorem invisible {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Fintype Y] [Fintype Z] (F : X →+ Y) (R : X →+ Z) (onto : Function.Surjective F)
    (smaller : Fintype.card Z<Fintype.card Y) : ∃ x,R x=0 ∧ F x≠0 := by
  classical
  by_contra! blocked
  choose t ht using onto
  have inj : Function.Injective (R ∘ t) := by
    intro a b h
    have eq : R (t a-t b)=0 := by exact (map_sub ..).trans (sub_eq_zero.mpr h)
    have cancel := blocked (t a-t b) eq
    rwa [map_sub,ht,ht,sub_eq_zero] at cancel
  exact (not_le_of_gt smaller) (Fintype.card_le_of_injective _ inj)

theorem blind_at_block (L : Datum d →+ Fibre) (rows : IndependentRows L) (B : Block d) :
    ∃ w : Datum d,restriction B w=0 ∧ L w≠0 := by
  obtain ⟨z,zero,nz⟩ := invisible (rowMap L) (scalarRead B) rows (by decide +kernel)
  have blind (u : Fibre) : restriction B (liftScalar u z)=0 := by
    funext j;rw [restrict_scalar,zero];simp
  by_cases first : L (liftScalar (1,0) z)=0
  · refine ⟨_,blind (0,1),fun h => nz ?_⟩
    exact Prod.ext first h
  · exact ⟨_,blind (1,0),first⟩

#print axioms invisible
#print axioms blind_at_block
end
end Erdos722.IndexFourMotions
