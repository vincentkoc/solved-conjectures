import Erdos722PencilDisplacementSpheres
import Erdos722CompositumSteinerConstruction

/-! For the aligned five- and nine-point designs, the three components
have distances one, two, two to each distinct origin in their affine support.
Each component has 21 nonzero displacements at distance one and 42 at two. -/
namespace Erdos722.PencilDistances
open CompositumPencils
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]
variable (E F : Subfield K) [Fintype E] [Fintype F]

theorem four_eight_profile {n : ℕ} (da : 2∣n) (db : 3∣n) (k : Fintype.card K=2^n)
    (e : Nat.card E=4) (f : Nat.card F=8) (x : K) (u d : localDirections E F) :
    Nat.card {c // classCost E F x c d 1}=1 ∧ Nat.card {c // classCost E F x c d 2}=2 ∧
    Nat.card {v // exactCost E F x u v 1}=21 ∧ Nat.card {v // exactCost E F x u v 2}=42 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨j,g⟩ := lattice_orders 2 E F (a:=2) (b:=3) (by decide) (by decide) da db k e f
  change Nat.card (↥(E⊔F))=64 at j
  change Nat.card (↥(E⊓F))=2 at g
  have size : Nat.card (↥(E⊔F))=(Nat.card F)^2 := by rw [j,f];decide
  obtain ⟨p,q⟩ := component_spheres E F size x d
  obtain ⟨a,b⟩ := displacement_spheres E F size x u
  have cc := three_direction_classes E F da db k e f
  have hh := product_units_order E F
  rw [g,e,f] at hh
  norm_num at hh
  exact ⟨p,by simpa only [cc] using q,by simpa only [hh] using a,by simpa only [j,hh] using b⟩

end Erdos722.PencilDistances

#print axioms Erdos722.PencilDistances.four_eight_profile
