import Erdos722DiagonalEditIndex
import Erdos722SteinerSlopeEditDistances

/-! # Index of the centre motions surviving a family of constant-preserving edits -/
namespace Erdos722.DiagonalPeriods

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

/-- The affine fields of the maximal centre which still give point symmetries after editing. -/
def survivors (hd : 3≤d) (g : Gauge d) (b : AllFillings d) : AddSubgroup (Datum d) where
  carrier := {v | pointMap g v ∈ automorphisms (design d hd b)}
  zero_mem' := by simp [pointMap_zero]
  add_mem' := by
    intro v w hv hw
    change pointMap g (v+w) ∈ automorphisms (design d hd b)
    rw [pointMap_add]
    exact Subgroup.mul_mem _ hv hw
  neg_mem' := by
    intro v hv
    change pointMap g (-v) ∈ automorphisms (design d hd b)
    have inv : pointMap g (-v)=(pointMap g v)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [←pointMap_add,add_neg_cancel,pointMap_zero]
    rw [inv]
    exact Subgroup.inv_mem _ hv

theorem survived_iff (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (b : AllFillings d)
    (v : Datum d) : v∈survivors hd g b ↔ ∀ B, Period (gaugePull g B (b B)) (restriction B v) :=
  (labelledShift_mem hd b (field g v)).trans (field_preserves hd g u b v)

theorem constant_restrict (B : Block d) (w : Fibre) : restriction B (fun _ => w) = fun _ => w := by
  funext i
  exact interpolate_const w _

/-- Keeping all constant translations allows each changed table to cost a factor of at most four. -/
theorem survivor_index (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (b : AllFillings d)
    (constant : ∀ w : Fibre,(fun _ => w)∈survivors hd g b) :
    (survivors hd g b).index ≤ 4^(changed (cosets g u) b).card := by
  let S := changed (cosets g u) b
  let H (B : Block d) := (IndexTwoMotions.periods (gaugePull g B (b B))).comap (restriction B)
  have eq : survivors hd g b=⨅ B : S,H B.val := by
    ext v
    rw [survived_iff hd g u,AddSubgroup.mem_iInf]
    constructor
    · exact fun all B => all B.val
    · intro pass B
      by_cases mem : B∈S
      · exact pass ⟨B,mem⟩
      · have same : b B=cosets g u B := by
          by_contra h
          exact mem (mem_changed.mpr (Ne.symm h))
        rw [same]
        exact (survived_iff hd g u _ v).mp ((centre_points hd g u _).mpr ⟨v,rfl⟩) B
  have cap (B : S) : (H B.val).index ≤ 4 := by
    have diag (w : Fibre) := (survived_iff hd g u b _).mp (constant w) B.val
    change ((IndexTwoMotions.periods _).comap _).index ≤ _
    rw [AddSubgroup.index_comap,AddMonoidHom.range_eq_top.mpr (restriction_onto _),AddSubgroup.relIndex_top_right]
    exact local_index_le_four _ fun w => by simpa only [constant_restrict] using diag w
  rw [eq]
  calc
    _ ≤ ∏ B : S,(H B.val).index := AddSubgroup.index_iInf_le _
    _ ≤ ∏ _B : S,4 := prod_le_prod' fun B _ => cap B
    _ = _ := by simp [S]

#print axioms survivors
#print axioms survivor_index
end
end Erdos722.DiagonalPeriods
