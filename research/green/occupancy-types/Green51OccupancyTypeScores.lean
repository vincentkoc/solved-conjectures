import Green51HistogramPressure

/-! # Fixed representation types and their linear scores -/

open scoped Pointwise

open Finset Real Green51NearTilingMenus
namespace Green51OccupancyTypes
open scoped Classical Pointwise
variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

def counts (B A : Finset G) (j : ℕ) := (univ.filter fun x => representation B A x=j).card

noncomputable def typed_samples (A : Finset G) (b : ℕ) (μ : ℕ → ℝ) :=
  (univ.powersetCard b).filter fun B => ∀ j∈range (A.card+1),(counts B A j:ℝ)=Fintype.card G*μ j

theorem mem_typed {A B : Finset G} {b : ℕ} {μ : ℕ → ℝ} : B∈typed_samples A b μ ↔
    B.card=b ∧ ∀ j∈range (A.card+1),(counts B A j:ℝ)=Fintype.card G*μ j := by
  classical
  simp [typed_samples]

theorem row_le (B A : Finset G) (x : G) : representation B A x≤A.card := by
  simpa only [representation,preimage_size] using card_le_card (inter_subset_right (s₁:=B) (s₂:=preimages A x))

theorem present (B A : Finset G) (x : G) : 0<counts B A (representation B A x) :=
  card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem histogram_sum (B A : Finset G) (φ : ℕ → ℝ) :
    (∑ x:G,φ (representation B A x))=∑ j∈range (A.card+1),(counts B A j:ℝ)*φ j := by
  have h (x : G) (_hx : x∈univ) : representation B A x∈range (A.card+1) := mem_range.mpr (Nat.lt_succ_of_le (row_le _ _ _))
  simpa only [sum_const,nsmul_eq_mul,counts] using (sum_fiberwise_of_maps_to' h φ).symm

theorem score_of_type {A B : Finset G} {b : ℕ} (ap : A.Nonempty) (order : Fintype.card G=b*A.card) {μ : ℕ → ℝ}
    (mem : B∈typed_samples A b μ) (φ : ℕ → ℝ) :
    score B A φ=b*(∑ j∈range (A.card+1),μ j*φ j) := by
  have hp : (0:ℝ)<A.card := by exact_mod_cast card_pos.mpr ap
  rw [score,histogram_sum]
  have eq : (∑ j∈range (A.card+1),(counts B A j:ℝ)*φ j)=Fintype.card G*(∑ j∈range (A.card+1),μ j*φ j) := by
    rw [mul_sum];apply sum_congr rfl;intro j hj;rw [(mem_typed.mp mem).2 j hj];ring
  rw [eq,order,Nat.cast_mul]
  field_simp

theorem positive_on_sample {A B : Finset G} {b : ℕ} {μ : ℕ → ℝ} (mem : B∈typed_samples A b μ) (x : G) :
    0<μ (representation B A x) := by
  have eq := (mem_typed.mp mem).2 _ (mem_range.mpr (Nat.lt_succ_of_le (row_le B A x)))
  have pos : (0:ℝ)<counts B A (representation B A x) := by exact_mod_cast present B A x
  have gp : (0:ℝ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
  exact pos_of_mul_pos_right (eq ▸ pos) gp.le

end Green51OccupancyTypes

#print axioms Green51OccupancyTypes.counts
#print axioms Green51OccupancyTypes.typed_samples
#print axioms Green51OccupancyTypes.row_le
#print axioms Green51OccupancyTypes.present
#print axioms Green51OccupancyTypes.histogram_sum
#print axioms Green51OccupancyTypes.score_of_type
#print axioms Green51OccupancyTypes.positive_on_sample
#print axioms Green51OccupancyTypes.mem_typed
