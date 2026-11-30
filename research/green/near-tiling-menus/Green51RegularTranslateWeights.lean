import Green51IntersectionWeights
import Green39RegularReadFamilies

/-! # A regular read inequality for translate representation histograms -/

open scoped Pointwise

open Finset Real Green39WeightedSubsetAverage Green39RegularReadFamilies
namespace Green51NearTilingMenus
open scoped Classical Pointwise
variable {G : Type*} [AddGroup G] [DecidableEq G] [Fintype G]

def preimages (A : Finset G) (x : G) := A.image (fun a => x-a)

theorem preimage_size (A : Finset G) (x : G) : (preimages A x).card=A.card :=
  card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h)

theorem incidence (A : Finset G) (x u : G) : u∈preimages A x ↔ x∈A.image (fun a => u+a) := by
  constructor
  · rintro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨a,ha,sub_add_cancel _ _⟩
  · rintro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨a,ha,add_sub_cancel_right _ _⟩

theorem incident_degree (A : Finset G) (u : G) : (univ.filter (fun x => u∈preimages A x)).card=A.card := by
  have eq : univ.filter (fun x => u∈preimages A x)=A.image (fun a => u+a) := by
    ext x;simp only [mem_filter,mem_univ,true_and,incidence]
  rw [eq,card_image_of_injective _ (add_right_injective _)]

def representation (B A : Finset G) (x : G) : ℕ := (B∩preimages A x).card

theorem representation_zero {B A : Finset G} {x : G} : representation B A x=0 ↔ x∉B+A := by
  rw [representation,card_eq_zero,eq_empty_iff_forall_notMem]
  simp only [mem_inter,not_and,Finset.mem_add,not_exists]
  constructor
  · intro none u hu a ha
    intro eq
    exact none u hu ((incidence A x u).mpr (mem_image.mpr ⟨a,ha,eq⟩))
  · intro none u hu ind
    obtain ⟨a,ha,eq⟩ := mem_image.mp ((incidence A x u).mp ind)
    exact none u hu a ha eq

theorem weighted_transform (A : Finset G) (ap : A.Nonempty) {b : ℕ}
    (order : Fintype.card G=b*A.card) {p q : ℝ} (pp : 0<p) (qp : 0<q) (norm : p+q=1)
    (f : ℕ → ℝ) (nonneg : ∀ j,0≤f j) :
    avg p q univ (fun B => ∏ x:G,(f (representation B A x))^((A.card:ℝ)⁻¹))≤
      (binomial_transform p q A.card f)^b := by
  let D := fun u => univ.filter fun x => u∈preimages A x
  have pos : (0:ℝ)<A.card := by exact_mod_cast card_pos.mpr ap
  have degrees (u:G) : ((D u).card:ℝ)*(A.card:ℝ)⁻¹=1 := by
    change ((univ.filter _).card:ℝ)*(A.card:ℝ)⁻¹=1
    rw [incident_degree,mul_inv_cancel₀ pos.ne']
  have reads (u x : G) (miss : x∉D u) (B : Finset G) : f (representation (insert u B) A x)=f (representation B A x) := by
    have off : u∉preimages A x := fun h => miss (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [representation,insert_inter_of_notMem off]
  have local_mean (x : G) : avg p q univ (fun B => f (representation B A x))=binomial_transform p q A.card f := by
    simpa only [representation,preimage_size] using intersection_average norm (preimages A x) f
  have bn : 0≤binomial_transform p q A.card f := by
    unfold binomial_transform;apply sum_nonneg;intro j hj;exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (nonneg j))
  calc
    _ ≤ ∏ x:G,(avg p q univ (fun B => f (representation B A x)))^((A.card:ℝ)⁻¹) :=
      product_bound D pp qp norm (inv_pos.mpr pos) degrees _ _ (fun x B => nonneg _) reads
    _ = ((binomial_transform p q A.card f)^((A.card:ℝ)⁻¹))^(Fintype.card G) := by simp [local_mean]
    _ = _ := by rw [←rpow_natCast,←rpow_mul bn,order,Nat.cast_mul,show (A.card:ℝ)⁻¹*((b:ℝ)*A.card)=b by field_simp,rpow_natCast]

end Green51NearTilingMenus

#print axioms Green51NearTilingMenus.preimages
#print axioms Green51NearTilingMenus.preimage_size
#print axioms Green51NearTilingMenus.incidence
#print axioms Green51NearTilingMenus.incident_degree
#print axioms Green51NearTilingMenus.representation
#print axioms Green51NearTilingMenus.representation_zero
#print axioms Green51NearTilingMenus.weighted_transform
