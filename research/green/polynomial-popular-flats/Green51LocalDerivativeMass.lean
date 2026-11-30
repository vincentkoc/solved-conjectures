import Green51DifferenceCosets
import Green51CosetFunctionSamples
import Green51PhysicalPopularRows

/-! # Multiplicity of target differences across the input cosets -/

open scoped Pointwise

open Finset Green53BasisHoles Green51SparseFlatMatchings Green51RectangularGraphFlats Green51PopularGraphDimensions
namespace Green51PolynomialPopularFlats
open scoped Classical Pointwise
local notation "F" => ZMod 2
variable {H Y : Type*} [Fintype H] [Fintype Y] [AddCommGroup H] [Module F H] [DecidableEq H] [AddCommGroup Y] [DecidableEq Y]

noncomputable def local_reps (f : H→Y) (w : H×Y) : Finset H := univ.filter fun x => f x+f (x+w.1)=w.2

theorem local_edge_mass (T : Finset (H×Y)) (f : H→Y) :
    (∑ w∈T, (local_reps f w).card)≤(active_rows (trials T) f).card := by
  classical
  let pairs := T.sigma fun w => local_reps f w
  let edge := fun p : (Σ _w : H×Y, H) => (p.2,p.2+p.1.1,p.1.2)
  have inj : Function.Injective edge := by
    rintro ⟨⟨a,u⟩,z⟩ ⟨⟨b,v⟩,y⟩ eq
    change (z,z+a,u)=(y,y+b,v) at eq
    obtain rfl : z=y := congrArg Prod.fst eq
    obtain rfl : a=b := add_left_cancel (congrArg (fun c : H×H×Y => c.2.1) eq)
    obtain rfl : u=v := congrArg (fun c : H×H×Y => c.2.2) eq
    rfl
  have sub : pairs.image edge⊆active_rows (trials T) f := by
    intro p hp
    obtain ⟨⟨w,z⟩,hw,rfl⟩ := mem_image.mp hp
    obtain ⟨wt,hz⟩ := mem_sigma.mp hw
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨z,mem_univ _,mem_image.mpr ⟨w,wt,rfl⟩⟩,(mem_filter.mp hz).2⟩
  simpa only [card_image_of_injective _ inj,pairs,card_sigma] using card_le_card sub

theorem derivative_partition {n x m : ℕ} (E : Cube n≃+Cube x×Cube m) (K H : Submodule F (Cube x))
    (c : (K×H)≃ₗ[F] Cube x) (add : ∀ (i : K) (u : H), c (i,u)=(i:Cube x)+(u:Cube x))
    (f : Cube x→Cube m) (w : H×Cube m) :
    (Green51PopularLayers.representatives (sample E.toEquiv f) (E.symm (w.1.val,w.2))).card=
      ∑ i : K, (local_reps (restrict_cube c.toEquiv f i) w).card := by
  classical
  rw [row_card]
  simp only [graph_reps,local_reps,card_filter]
  rw [←c.toEquiv.sum_comp]
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro z _
  change (if f (c (i,z))+f (c (i,z)+(w.1:Cube x))=w.2 then 1 else 0) =
    (if f (c (i,z))+f (c (i,z+w.1))=w.2 then 1 else 0)
  simp [add,add_assoc]

theorem total_required {n x m : ℕ} (E : Cube n≃+Cube x×Cube m) (K H : Submodule F (Cube x))
    (c : (K×H)≃ₗ[F] Cube x) (add : ∀ (i : K) (u : H), c (i,u)=(i:Cube x)+(u:Cube x))
    (f : Cube x→Cube m) (U : Finset (Cube n)) (h : ℕ) (hit : U⊆popular (sample E.toEquiv f) h) :
    h*(local_targets E H U).card ≤ ∑ i : K, (active_rows (trials (local_targets E H U)) (restrict_cube c.toEquiv f i)).card := by
  let T := local_targets E H U
  calc
    _ = ∑ _w∈T, h := by simp [T,Nat.mul_comm]
    _ ≤ ∑ w∈T, ∑ i : K, (local_reps (restrict_cube c.toEquiv f i) w).card := by
      apply sum_le_sum
      intro w hw
      rw [←derivative_partition E K H c add]
      exact (mem_filter.mp (hit (mem_filter.mp hw).2.2)).2
    _ = ∑ i : K, ∑ w∈T, (local_reps (restrict_cube c.toEquiv f i) w).card := sum_comm
    _ ≤ _ := sum_le_sum fun i _ => local_edge_mass T _

end Green51PolynomialPopularFlats

#print axioms Green51PolynomialPopularFlats.local_reps
#print axioms Green51PolynomialPopularFlats.local_edge_mass
#print axioms Green51PolynomialPopularFlats.derivative_partition
#print axioms Green51PolynomialPopularFlats.total_required
