import Erdos478AffineCollisionRootObstruction
import Erdos478ProgressionPairSelection

/-! A box of arbitrary rank costs at most rank plus one in a family of
degree-separated factorial collision pairs, outside a fixed prime obstruction. -/
namespace Erdos478.AffineEndpointSets
open Finset ProgressionErasures PrimeSpacing
open scoped Classical
noncomputable section

theorem at_most_rank_succ {r n p K H : ℕ} [Fact p.Prime] (x k : Fin n → ℕ)
    (pairs : ∀ i,Collision p (x i) (k i)) (cap : ∀ i,k i≤K) (large : ∀ i,1<k i)
    (square : ∀ i j,i<j → (k i)^2<k j)
    (good : ¬Exceptional (obstruction (r+1) K) p (coefficientBound r H))
    {W : Finset ℕ} (box : InBox p r H W) :
    (univ.filter (fun i => x i∈W ∨ x i+k i∈W)).card≤r+1 := by
  let s := r+1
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
  obtain ⟨a,nz,short,lin⟩ := box_endpoint_relation box (fun i => y i.castSucc) (y (Fin.last s))
    (fun i => inside _) (inside _)
  exact good (exceptional_of_roots T (fun i => (y i:ZMod p)) eligible roots
    (fun i => (degree i).symm ▸ large _) (fun i j h => by rw [degree,degree];exact square _ _ (inc h))
    a nz short lin)

theorem alternate_bands {n N : ℕ} (room : 2*n≤N) (k : Fin N → ℕ)
    (pos : ∀ i,0<k i) (inc : StrictMono k)
    (apart : ∀ i j l,i<j → j<l → k j*k i<k l) :
    ∃ f : Fin n → Fin N,StrictMono f ∧ (∀ i,1<k (f i)) ∧
      ∀ i j,i<j → (k (f i))^2<k (f j) := by
  let f (i : Fin n) : Fin N := ⟨2*i.val+1,by have := i.isLt;omega⟩
  have strict : StrictMono f := by
    intro i j lt
    change 2*i.val+1<2*j.val+1
    omega
  refine ⟨f,strict,?_,?_⟩
  · intro i
    let z : Fin N := ⟨0,by have := (f i).isLt;omega⟩
    have lt : z<f i := by change 0<2*i.val+1;omega
    exact lt_of_le_of_lt (pos z) (inc lt)
  · intro i j lt
    let mid : Fin N := ⟨2*i.val+2,by have := (f j).isLt;dsimp [f] at *;omega⟩
    have im : f i < mid := by change 2*i.val+1<2*i.val+2;omega
    have mj : mid < f j := by change 2*i.val+2<2*j.val+1;omega
    rw [pow_two]
    exact (Nat.mul_le_mul_right _ (inc im).le).trans_lt (apart _ _ _ im mj)

#print axioms at_most_rank_succ
#print axioms alternate_bands
end
end Erdos478.AffineEndpointSets
