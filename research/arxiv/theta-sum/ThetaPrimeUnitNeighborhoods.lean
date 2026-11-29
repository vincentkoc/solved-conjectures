import ThetaClassResidualLaws
import ThetaHardyPowerPrimeLaw

/-! A factorial unit residue specifies a cylinder and every open unit neighborhood contains one. -/
noncomputable section
open Filter Topology Set
namespace Arxiv.«2501.03234».ThetaPrimeUnitNeighborhoods
open ThetaProfiniteUnits ThetaConditionalHaar ThetaIdentityFiber

local instance (n : ℕ) : NeZero n.factorial := ⟨(Nat.factorial_pos _).ne'⟩

def address (x : G) (n : ℕ) := (projection n x:ZMod n.factorial).val
lemma below (x : G) (n : ℕ) : address x n<n.factorial := ZMod.val_lt _
lemma coprime (x : G) (n : ℕ) : (address x n).Coprime n.factorial := ZMod.val_coe_unit_coprime _
lemma compatible (x : G) {i j : ℕ} (h : i≤j) : address x j%i.factorial=address x i := by
  symm
  unfold address
  rw [← projection_restrict x h,ThetaProfiniteUnits.restrict,ZMod.unitsMap_val,← ZMod.natCast_zmod_val (projection j x:ZMod j.factorial),
    ZMod.cast_natCast (Nat.factorial_dvd_factorial h),ZMod.val_natCast,ZMod.natCast_zmod_val]

lemma refines {x z : G} {i j : ℕ} (h : i≤j) (e : address z j=address x j) :
    projection i z=projection i x := by
  apply Units.ext
  apply ZMod.val_injective
  change address z i=address x i
  rw [← compatible z h,← compatible x h,e]

lemma cell_eq (x : G) (n : ℕ) : fibre n.factorial (address x n)={z | address z n=address x n} := by
  ext z
  change (if address z n.factorial%n.factorial=address x n then (1:ℝ) else 0)=1 ↔ _
  rw [compatible z (Nat.self_le_factorial _)]
  simp

theorem basis {U : Set G} (ho : IsOpen U) {x : G} (hx : x∈U) :
    ∃ n : ℕ, fibre n.factorial (address x n)⊆U := by
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨I,W,hW,hsub⟩ := isOpen_pi_iff.mp hV x.val hx
  classical
  refine ⟨I.sup id,?_⟩
  intro z hz
  rw [cell_eq] at hz
  apply hsub
  intro i hi
  have e := refines (Finset.le_sup (f:=id) (show i∈I from hi)) hz
  change z.val i=x.val i at e
  rw [e]
  exact (hW i hi).2

#print axioms cell_eq
#print axioms basis
end Arxiv.«2501.03234».ThetaPrimeUnitNeighborhoods
