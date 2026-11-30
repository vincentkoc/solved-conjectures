import Green51SliceCosetIncidence

/-! # Two complementary subspaces suffice to insert any prescribed flat -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green51PlantedSumsetFlats
open scoped Classical Pointwise
local notation "F" => ZMod 2

def arms_budget (k : ℕ) := 2^(k/2)+2^(k-k/2)

theorem plant_prescribed {n k : ℕ} (A : Finset (Cube n)) (H : Submodule F (Cube n))
    (dim : Module.finrank F H=k) (v : Cube n) :
    ∃ R : Finset (Cube n), R.card ≤ arms_budget k ∧
      v +ᵥ (H:Set (Cube n)) ⊆ (↑((A∪R)+(A∪R)):Set (Cube n)) := by
  classical
  let d := k/2
  let e : (Cube d×Cube (k-d))≃ₗ[F] H := LinearEquiv.ofFinrankEq _ _ (by simp [Cube,Module.finrank_prod,dim];dsimp [d];omega)
  let X : Finset (Cube n) := univ.image (fun x : Cube d => v+(e (x,0)).val)
  let Y : Finset (Cube n) := univ.image (fun y : Cube (k-d) => (e (0,y)).val)
  have hx : X.card ≤ 2^d := (card_image_le).trans (by simp [Cube,Fintype.card_pi])
  have hy : Y.card ≤ 2^(k-d) := (card_image_le).trans (by simp [Cube,Fintype.card_pi])
  refine ⟨X∪Y,(card_union_le ..).trans (Nat.add_le_add hx hy),?_⟩
  intro z hz
  obtain ⟨w,hw,rfl⟩ := hz
  obtain ⟨⟨x,y⟩,xy⟩ := e.surjective ⟨w,hw⟩
  have ax : v+(e (x,0)).val ∈ A∪(X∪Y) := mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,rfl⟩))
  have byy : (e (0,y)).val ∈ A∪(X∪Y) := mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨y,mem_univ _,rfl⟩))
  have eq : v+(e (x,0)).val+(e (0,y)).val = v+w := by
    have pair : (x,0)+(0,y)=(x,y) := by simp
    have s := congrArg Subtype.val (show e (x,0)+e (0,y)=⟨w,hw⟩ by rw [←map_add,pair,xy])
    change (e (x,0)).val+(e (0,y)).val=w at s
    rw [add_assoc,s]
  change v+w ∈ (A∪(X∪Y))+(A∪(X∪Y))
  rw [←eq]
  exact add_mem_add ax byy

theorem available_flat {n k : ℕ} (dim : k ≤ n) : ∃ H : Submodule F (Cube n), Module.finrank F H=k := by
  have size : Module.finrank F (Cube k) ≤ Module.finrank F (Cube n) := by simpa [Cube] using dim
  obtain ⟨J,inj⟩ := (finrank_le_iff_exists_linearMap (R:=F)).mp size
  refine ⟨J.range,?_⟩
  simpa [Cube] using (LinearEquiv.ofInjective J inj).finrank_eq.symm

end Green51PlantedSumsetFlats

#print axioms Green51PlantedSumsetFlats.arms_budget
#print axioms Green51PlantedSumsetFlats.plant_prescribed
#print axioms Green51PlantedSumsetFlats.available_flat
