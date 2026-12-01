import Green1DyadicTowerEncoding
import FormalConjectures.GreensOpenProblems.«1»

/-! Layer counts for an arbitrary finite collection of positive odd labels. -/

open Finset Green1DyadicTowerEncoding

namespace Green1OddTowerCardinalities

def towerSet (B : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (range n).biUnion (fun i => B.image (fun b => b*2^i))

def layer (B S : Finset ℕ) (i : ℕ) : Finset ℕ := B.filter (fun b => b*2^i ∈ S)

theorem layer_sub (B S : Finset ℕ) (i : ℕ) : layer B S i ⊆ B := filter_subset _ _

theorem card_layers {B S : Finset ℕ} (odd : ∀ b ∈ B, b%2=1) {n : ℕ} (hs : S ⊆ towerSet B n) :
    S.card = ∑ i ∈ range n,(layer B S i).card := by
  let F (i : ℕ) := (layer B S i).image (fun b => b*2^i)
  have cover : S = (range n).biUnion F := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp (hs hx)
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx'
      exact mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hx⟩,rfl⟩⟩
    · intro hx
      obtain ⟨i,_,y⟩ := mem_biUnion.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp y
      exact (mem_filter.mp hb).2
  have dis : ((range n : Finset ℕ) : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,e⟩ := mem_image.mp hy
    exact hij ((unique_odd (odd b (layer_sub _ _ _ hb)) (odd a (layer_sub _ _ _ ha)) j i e).1.symm)
  calc S.card = ((range n).biUnion F).card := congrArg Finset.card cover
       _ = ∑ i ∈ range n, (F i).card := card_biUnion dis
       _ = _ := sum_congr rfl fun i _ => card_image_of_injective _ fun a b h =>
         Nat.eq_of_mul_eq_mul_right (by positivity : 0<2^i) h

theorem neighbours {B S : Finset ℕ} (hf : IsSumFree (S : Set ℕ)) (i : ℕ) :
    Disjoint (layer B S i) (layer B S (i+1)) := by
  apply disjoint_left.mpr
  intro b ha hb
  have x := (mem_filter.mp ha).2
  have y := (mem_filter.mp hb).2
  apply isSumFree_iff.mp hf _ x _ x
  change b*2^i + b*2^i ∈ S
  have e : b*2^(i+1)=b*2^i + b*2^i := by rw [pow_succ,← Nat.mul_assoc,Nat.mul_two]
  rw [← e]
  exact y

theorem adjacent_cap {B S : Finset ℕ} (hf : IsSumFree (S : Set ℕ)) (i : ℕ) :
    (layer B S i).card+(layer B S (i+1)).card ≤ B.card := by
  rw [← card_union_of_disjoint (neighbours hf i)]
  exact card_le_card (union_subset (layer_sub ..) (layer_sub ..))

theorem saturated {B S : Finset ℕ} (hf : IsSumFree (S : Set ℕ)) (i : ℕ)
    (he : (layer B S i).card+(layer B S (i+1)).card=B.card) :
    layer B S (i+1)=B\layer B S i := by
  have hd := neighbours (B:=B) hf i
  rw [← card_union_of_disjoint hd] at he
  have hu := eq_of_subset_of_card_le (union_subset (layer_sub B S i) (layer_sub B S (i+1))) he.ge
  ext b
  have imp : b ∈ layer B S i → b ∈ layer B S (i+1) → False := fun h₁ h₂ => disjoint_left.mp hd h₁ h₂
  have hmem := Finset.ext_iff.mp hu b
  simp only [mem_sdiff,mem_union] at *
  tauto

end Green1OddTowerCardinalities
