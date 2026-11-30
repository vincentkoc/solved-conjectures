import Erdos478PencilGridExponents
import Erdos478ReciprocalExceptionCount
import Erdos478TranslatedPencilGrid
import Erdos478PolynomialErasureCapacity

/-! A pole-free reciprocal pullback meets only boundedly many separated factorial collision pairs. -/
namespace Erdos478.ProjectiveErasures
open QuadraticPencils PrimeSpacing ProgressionErasures PolynomialErasures Finset
open scoped Pointwise Classical
noncomputable section

def ReciprocalCarrier (p K m : ℕ) (W : Finset ℕ) : Prop :=
  ∃ (u t w : ZMod p) (C : Finset (ZMod p)),u≠0 ∧ (C+C).card≤K*C.card ∧
    C.card^(2*m+1)≤p^m ∧ ∀ j∈W,t+(j:ZMod p)≠0 ∧ ∃ v : ZMod p,v*(t+j)=u ∧ v+w∈C

theorem scaled_row_vanish {F : Type*} [Field F] {s : ℕ} (a : Fin s → ℤ) (x : Fin s → F)
    (t u : F) (nz : u≠0) (ok : ∀ i,t+x i≠0)
    (rel : ∑ i,(a i:F)*(u/(t+x i))=0) : (numerator a x).eval t=0 := by
  have z : u*(∑ i,(a i:F)/(t+x i))=0 := by
    rw [Finset.mul_sum]
    convert rel using 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [cleared_reciprocals _ _ _ ok,(mul_eq_zero.mp z).resolve_left nz,mul_zero]

theorem reciprocal_pair_capacity {p K m s n T B : ℕ} [Fact p.Prime]
    (x k : Fin n → ℕ) (pairs : ∀ i,Collision p (x i) (k i)) (cap : ∀ i,k i≤T)
    (sq : ∀ i j,i<j → (k i)^2<k j) (sp : 0<s)
    (dim : K^4+1≤s) (gap : (2*s+2)*m+1≤(s-(K^4+1))*(2*m+1))
    (bp : 0<B) (root : p≤B^(2*s+2)) (high : ((s+1)^(K^4+1)*K^2)^(2*m+1)≤B)
    (clear : ¬ReciprocalException s T p B) {W : Finset ℕ} (carrier : ReciprocalCarrier p K m W) :
    (univ.filter (fun i => x i∈W ∨ x i+k i∈W)).card≤s+s+(s+2) := by
  by_contra! many
  let E := univ.filter (fun i => x i∈W ∨ x i+k i∈W)
  have inc : StrictMono k := fun i j lt => (Nat.le_self_pow (by decide : 2≠0) (k i)).trans_lt (sq i j lt)
  obtain ⟨g,strict,hit⟩ := long_selected_indices k inc E (s:=s+s) (L:=s+2) many.le
  have chooseEnd (i : Fin (s+s)) : ∃ y∈W,y=x (g i) ∨ y=x (g i)+k (g i) := by
    rcases (mem_filter.mp (hit i).1).2 with h|h
    · exact ⟨_,h,Or.inl rfl⟩
    · exact ⟨_,h,Or.inr rfl⟩
  choose y inside side using chooseEnd
  choose e eligible deg roots using fun i => endpoint_root Fact.out (pairs (g i)) (cap (g i)) (side i)
  obtain ⟨u,t,w,C,nc,dbl,size,contains⟩ := carrier
  obtain ⟨A,ac,ad,shift⟩ := translated_additive_carrier C w
  have small : (A+A).card≤K*A.card := ac ▸ ad.trans dbl
  have fit := pencil_grid_fits bp sp dim gap root high (ac ▸ size)
  let f (i : Fin (s+s)) := u/(t+(y i:ZMod p))
  have member (i) : f i∈A := by
    obtain ⟨nz,v,eq,h⟩ := contains _ (inside i)
    exact shift _ (by simpa only [f,←(eq_div_iff nz).mpr eq] using h)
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
  · refine ⟨t,?_,?_⟩
    · rw [leftRow,Polynomial.eval_mul,scaled_row_vanish a _ t u nc
        (fun i => (contains _ (inside (i.castAdd s))).1) ra,mul_zero]
    · exact scaled_row_vanish b _ t u nc (fun j => (contains _ (inside (j.natAdd s))).1) rb

#print axioms ReciprocalCarrier
#print axioms reciprocal_pair_capacity
end
end Erdos478.ProjectiveErasures
