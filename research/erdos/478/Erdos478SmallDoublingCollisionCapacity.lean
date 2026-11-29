import Erdos478SublinearCarrierGrid
import Erdos478BoxCollisionCapacity

/-! A small-doubling carrier cannot intercept too many of the selected
factorial collisions, even when the erased set has holes. -/
namespace Erdos478.DoublingErasures
open Finset ProgressionErasures PrimeSpacing AffineEndpointSets
open scoped Classical Pointwise
noncomputable section

def HasCarrier (p K m : ℕ) (W : Finset ℕ) : Prop :=
  ∃ C : Finset (ZMod p),(C+C).card≤K*C.card ∧ C.card^(m+1)≤p^m ∧ ∀ y∈W,(y:ZMod p)∈C

theorem at_most_capacity {K m n p K₀ B : ℕ} [Fact p.Prime] (x k : Fin n → ℕ)
    (pairs : ∀ i,Collision p (x i) (k i)) (cap : ∀ i,k i≤K₀) (two : ∀ i,1<k i)
    (square : ∀ i j,i<j → (k i)^2<k j)
    (bp : 0<B) (root : p≤B^(capacity K m+1)) (large : growthConstant K m^(m+1)≤B)
    (good : ¬Exceptional (obstruction (capacity K m) K₀) p B)
    {W : Finset ℕ} (carrier : HasCarrier p K m W) :
    (univ.filter (fun i => x i∈W ∨ x i+k i∈W)).card≤capacity K m := by
  let s := capacity K m
  let E := univ.filter (fun i => x i∈W ∨ x i+k i∈W)
  by_contra! many
  have size : s+1≤E.card := many
  let f (i : Fin (s+1)) := E.orderEmbOfFin rfl (i.castLE size)
  have inc : StrictMono f := fun i j lt => (E.orderEmbOfFin rfl).strictMono (by exact lt)
  have chooseEnd (i : Fin (s+1)) : ∃ y∈W,y=x (f i) ∨ y=x (f i)+k (f i) := by
    have hit := (mem_filter.mp (E.orderEmbOfFin_mem rfl (i.castLE size))).2
    rcases hit with h|h
    · exact ⟨_,h,Or.inl rfl⟩
    · exact ⟨_,h,Or.inr rfl⟩
  choose y inside side using chooseEnd
  have types (i : Fin (s+1)) := endpoint_root Fact.out (pairs (f i)) (cap (f i)) (side i)
  choose T eligible degree roots using types
  obtain ⟨C,small,lim,contains⟩ := carrier
  obtain ⟨a,nz,short,lin⟩ := relation_in_small_doubling_carrier bp root large C small lim
    (fun i => (y i.castSucc:ZMod p)) (y (Fin.last s)) (fun i => contains _ (inside _)) (contains _ (inside _))
  exact good (exceptional_of_roots T (fun i => (y i:ZMod p)) eligible roots
    (fun i => (degree i).symm ▸ two _) (fun i j h => by rw [degree,degree];exact square _ _ (inc h))
    a nz short lin)

#print axioms HasCarrier
#print axioms at_most_capacity
end
end Erdos478.DoublingErasures
