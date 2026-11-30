import Erdos478PencilGridExponents
import Erdos478PencilExceptionCount
import Erdos478TranslatedPencilGrid
import Erdos478PolynomialErasureCapacity

/-! A single quadratic pullback can meet only boundedly many separated collision pairs
outside the determinant-exception primes. -/
namespace Erdos478.QuadraticPencils
open PrimeSpacing ProgressionErasures PolynomialErasures Finset
open scoped Pointwise Classical
noncomputable section

def PencilCarrier (p K m : ℕ) (W : Finset ℕ) : Prop :=
  ∃ (u v w : ZMod p) (C : Finset (ZMod p)),(u≠0 ∨ v≠0) ∧ (C+C).card≤K*C.card ∧
    C.card^(2*m+1)≤p^m ∧ ∀ j∈W,u*(j:ZMod p)^2+v*j+w∈C

theorem pencil_pair_capacity {p K m s n T B : ℕ} [Fact p.Prime]
    (x k : Fin n → ℕ) (pairs : ∀ i,Collision p (x i) (k i)) (cap : ∀ i,k i≤T)
    (sq : ∀ i j,i<j → (k i)^2<k j) (sp : 0<s)
    (dim : K^4+1≤s) (gap : (2*s+2)*m+1≤(s-(K^4+1))*(2*m+1))
    (bp : 0<B) (root : p≤B^(2*s+2)) (high : ((s+1)^(K^4+1)*K^2)^(2*m+1)≤B)
    (clear : ¬PencilException s T p B) {W : Finset ℕ} (carrier : PencilCarrier p K m W) :
    (univ.filter (fun i => x i∈W ∨ x i+k i∈W)).card≤s+s+3 := by
  by_contra! many
  let E := univ.filter (fun i => x i∈W ∨ x i+k i∈W)
  have inc : StrictMono k := fun i j lt => (Nat.le_self_pow (by decide : 2≠0) (k i)).trans_lt (sq i j lt)
  obtain ⟨g,strict,hit⟩ := long_selected_indices k inc E (s:=s+s) (L:=3) many.le
  have chooseEnd (i : Fin (s+s)) : ∃ y∈W,y=x (g i) ∨ y=x (g i)+k (g i) := by
    rcases (mem_filter.mp (hit i).1).2 with h|h
    · exact ⟨_,h,Or.inl rfl⟩
    · exact ⟨_,h,Or.inr rfl⟩
  choose y inside side using chooseEnd
  choose e eligible deg roots using fun i => endpoint_root Fact.out (pairs (g i)) (cap (g i)) (side i)
  obtain ⟨u,v,w,C,nc,dbl,size,contains⟩ := carrier
  obtain ⟨A,ac,ad,shift⟩ := translated_additive_carrier C w
  have small : (A+A).card≤K*A.card := ac ▸ ad.trans dbl
  have fit := pencil_grid_fits bp sp dim gap root high (ac ▸ size)
  let f (i : Fin (s+s)) := u*(y i:ZMod p)^2+v*y i
  have member (i) : f i∈A := shift _ (contains _ (inside i))
  obtain ⟨a,na,ha,ra⟩ := short_additive_relation sp A small fit (fun i => f (i.castAdd s)) (fun i => member _)
  obtain ⟨b,nb,hb,rb⟩ := short_additive_relation sp A small fit (fun j => f (j.natAdd s)) (fun j => member _)
  apply clear
  refine ⟨e,fun i => (y i:ZMod p),a,b,eligible,?_,?_,roots,na,nb,ha,hb,?_⟩
  · intro i
    rw [deg]
    exact (hit i).2
  · intro i j h
    rw [deg,deg]
    exact sq _ _ (strict h)
  · exact minor_of_relations nc a b _ _ ra rb

#print axioms PencilCarrier
#print axioms pencil_pair_capacity
end
end Erdos478.QuadraticPencils
