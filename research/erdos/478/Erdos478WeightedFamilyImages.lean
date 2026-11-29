import Erdos478SharedFamilyCharge

/-! # Joint image bounds for independently scaled collections of factorial windows -/
namespace Erdos478.AnchorQuotients.Anchor
open Finset Real
open scoped Classical
noncomputable section
variable {ℓ v p : ℕ}

theorem image_entries (S : Finset (Anchor ℓ v p)) (c : Anchor ℓ v p → ZMod p) (h : ℕ) :
    (S ×ˢ range (h+1)).image (entry c)=S.biUnion (fun a => a.scaled h (c a)) := by
  ext x
  constructor
  · rintro hx
    obtain ⟨⟨a,i⟩,m,rfl⟩ := mem_image.mp hx
    obtain ⟨ma,hi⟩ := mem_product.mp m
    exact mem_biUnion.mpr ⟨a,ma,mem_scaled.mpr ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),rfl⟩⟩
  · intro hx
    obtain ⟨a,ma,m⟩ := mem_biUnion.mp hx
    obtain ⟨i,hi,eq⟩ := mem_scaled.mp m
    exact mem_image.mpr ⟨(a,i),mem_product.mpr ⟨ma,mem_range.mpr (by omega)⟩,eq⟩

/-- The error term from accidental coincidences is linear in the number of windows.
One valuation budget controls all pairs of source/representative windows jointly. -/
theorem rescaled_family_bound [Fact p.Prime] (prime : ℓ.Prime) (hv : 0<v) (S : Finset (Anchor ℓ v p))
    (c : Anchor ℓ v p → ZMod p) {Q H h : ℕ} (le : h≤H) (valid : ∀ a∈S,a.q≤Q ∧ a.s+h<p ∧ c a≠0) :
    (S.card:ℝ)*(h+1)≤(S.biUnion (fun a => a.scaled h (c a))).card+(S.card:ℝ)^2+
      S.card*h*sqrt (weightedScore 1 0 p Q H) := by
  let P := S ×ˢ range (h+1)
  obtain ⟨D,r,sub,eq,spec⟩ := lost_indices P (entry c)
  let color (z : Slot ℓ v p) := (z.1,(r z).1)
  have maps (z) (m : z∈D) : color z∈S ×ˢ S :=
    mem_product.mpr ⟨(mem_product.mp (sub m)).1,(mem_product.mp (spec z m).1).1⟩
  have loss := loss_from_pairs D _ color maps
  have charge := family_charge prime hv S c le valid D r sub spec
  let W := weightedScore 1 0 p Q H
  have nz : 0≤W := sum_nonneg (fun z _ => pairWeight_nonneg p z)
  have root : sqrt (((S ×ˢ S).card:ℝ)*(parallelPairs D color).card)≤S.card*h*sqrt W := by
    apply (sqrt_le_left (by positivity)).mpr
    rw [card_product,Nat.cast_mul]
    calc _≤((S.card:ℝ)*S.card)*((h:ℝ)^2*W) := mul_le_mul_of_nonneg_left charge (by positivity)
         _=_ := by rw [mul_pow,Real.sq_sqrt nz];ring
  have num : (D.card:ℝ)+(S.biUnion (fun a => a.scaled h (c a))).card=S.card*(h+1:ℝ) := by
    dsimp only [P] at eq
    rw [image_entries S c h,card_product,card_range] at eq
    exact_mod_cast eq
  rw [←num]
  rw [card_product,Nat.cast_mul] at loss
  change D.card≤(S.card:ℝ)*S.card+sqrt (((S.card:ℝ)*S.card)*(parallelPairs D color).card) at loss
  rw [card_product,Nat.cast_mul] at root
  dsimp only [W] at root
  linarith only [loss,root,pow_two (S.card:ℝ)]

#print axioms image_entries
#print axioms rescaled_family_bound
end
end Erdos478.AnchorQuotients.Anchor
