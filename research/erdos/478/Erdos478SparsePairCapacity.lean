import Erdos478SparseGridCalibration
import Erdos478UniformSparseObstruction
import Erdos478TranslatedPencilGrid
import Erdos478PolynomialErasureCapacity

/-! The number of separated factorial collisions touched by one sparse polynomial pullback is bounded by its number of terms and the chosen row length. -/
namespace Erdos478.SparseCoordinates
open PrimeSpacing ProgressionErasures PolynomialErasures QuadraticPencils Finset
open scoped Pointwise Classical
noncomputable section

def SparseCarrierAt (p K m d t : ℕ) (W : Finset ℕ) : Prop :=
  ∃ (e : Fin t → ℕ) (c : Fin t → ZMod p) (w : ZMod p) (C : Finset (ZMod p)),
    Function.Injective e ∧ (∀ i,0<e i) ∧ (∀ i,e i≤d) ∧ c≠0 ∧ (C+C).card≤K*C.card ∧
    C.card^(t*m+1)≤p^m ∧ ∀ j∈W,sparseValue e c (j:ZMod p)+w∈C

def SparseCarrier (p K m d : ℕ) (W : Finset ℕ) : Prop := ∃ t≤d,SparseCarrierAt p K m d t W

theorem sparse_pair_capacity {p K m d t s n T B : ℕ} [Fact p.Prime]
    (x k : Fin n → ℕ) (pairs : ∀ i,Collision p (x i) (k i)) (cap : ∀ i,k i≤T)
    (sq : ∀ i j,i<j → (k i)^2<k j) (sp : 0<s)
    (dim : K^4+1≤s) (gap : (t*s+2)*m+1≤(s-(K^4+1))*(t*m+1))
    (bp : 0<B) (root : p≤B^(t*s+2)) (high : ((s+1)^(K^4+1)*K^2)^(t*m+1)≤B)
    (clear : ¬SparseException s t d T p B) {W : Finset ℕ} (carrier : SparseCarrierAt p K m d t W) :
    (univ.filter (fun i => x i∈W ∨ x i+k i∈W)).card≤t*s+(d+1) := by
  by_contra! many
  let H := univ.filter (fun i => x i∈W ∨ x i+k i∈W)
  have inc : StrictMono k := fun i j lt => (Nat.le_self_pow (by decide : 2≠0) (k i)).trans_lt (sq i j lt)
  obtain ⟨g,strict,hit⟩ := long_selected_indices k inc H (s:=t*s) (L:=d+1) many.le
  have chooseEnd (i : Fin (t*s)) : ∃ y∈W,y=x (g i) ∨ y=x (g i)+k (g i) := by
    rcases (mem_filter.mp (hit i).1).2 with h|h
    · exact ⟨_,h,Or.inl rfl⟩
    · exact ⟨_,h,Or.inr rfl⟩
  choose y inside side using chooseEnd
  choose v types deg roots using fun i => endpoint_root Fact.out (pairs (g i)) (cap (g i)) (side i)
  obtain ⟨e,c,w,C,inj,pos,sm,nc,dbl,size,contains⟩ := carrier
  obtain ⟨A,ac,ad,shift⟩ := translated_additive_carrier C w
  have small : (A+A).card≤K*A.card := ac ▸ ad.trans dbl
  have fit := ratio_grid_fits bp sp dim gap root high (ac ▸ size)
  let z (i : Fin (t*s)) : ZMod p := y i
  have member (i : Fin (t*s)) : sparseValue e c (z i)∈A := shift _ (contains _ (inside i))
  choose a non hb rel using fun i : Fin t => short_additive_relation sp A small fit
    (fun l => sparseValue e c (endpointRows z i l)) (fun l => member _)
  apply clear
  refine ⟨v,z,e,a,types,?_,?_,roots,inj,pos,sm,non,hb,det_zero_of_relations e c nc a (endpointRows z) rel⟩
  · intro i
    rw [deg]
    exact (hit i).2
  · intro i j h
    rw [deg,deg]
    exact sq _ _ (strict h)

#print axioms SparseCarrierAt
#print axioms SparseCarrier
#print axioms sparse_pair_capacity
end
end Erdos478.SparseCoordinates
