import Erdos478FractionalLinearCarriers

/-! A common finite collision budget for arbitrary mixtures of quadratic and projective pullbacks. -/
namespace Erdos478.ProjectiveErasures
open Finset QuadraticPencils PrimeSpacing
open scoped Pointwise Classical
noncomputable section

def MixedCarrier (p K m : ℕ) (W : Finset ℕ) : Prop :=
  PencilCarrier p K m W ∨ MatrixCarrier p K m W

theorem mixed_carrier_doubling_mono {p K K' m : ℕ} (le : K≤K') {W : Finset ℕ} :
    MixedCarrier p K m W → MixedCarrier p K' m W := by
  rintro (⟨a,b,c,C,nz,dbl,size,inc⟩|⟨a,b,c,d,C,nz,dbl,size,inc⟩)
  · exact Or.inl ⟨a,b,c,C,nz,dbl.trans (Nat.mul_le_mul_right _ le),size,inc⟩
  · exact Or.inr ⟨a,b,c,d,C,nz,dbl.trans (Nat.mul_le_mul_right _ le),size,inc⟩

theorem mixed_pair_capacity {p K m s n T B : ℕ} [Fact p.Prime] (kp : 0<K)
    (x k : Fin n → ℕ) (pairs : ∀ i,Collision p (x i) (k i)) (cap : ∀ i,k i≤T)
    (sq : ∀ i j,i<j → (k i)^2<k j) (sp : 0<s) (dim : K^4+1≤s)
    (gap : (2*s+2)*m+1≤(s-(K^4+1))*(2*m+1)) (bp : 0<B)
    (root : p≤B^(2*s+2)) (high : ((s+1)^(K^4+1)*K^2)^(2*m+1)≤B)
    (quad : ¬PencilException s T p B) (recip : ¬ReciprocalException s T p B)
    {W : Finset ℕ} (hc : MixedCarrier p K m W) :
    (univ.filter (fun i => x i∈W ∨ x i+k i∈W)).card≤(s+s+3)+(s+s+(s+2)) := by
  let H (w : Finset ℕ) := univ.filter (fun i => x i∈w ∨ x i+k i∈w)
  have first (U : Finset ℕ) (hu : PencilCarrier p K m U) : (H U).card≤s+s+3 :=
    pencil_pair_capacity x k pairs cap sq sp dim gap bp root high quad hu
  have second (V : Finset ℕ) (hv : ReciprocalCarrier p K m V) : (H V).card≤s+s+(s+2) :=
    reciprocal_pair_capacity x k pairs cap sq sp dim gap bp root high recip hv
  have split : PencilCarrier p K m W ∨ ∃ U V : Finset ℕ,W⊆U∪V ∧ PencilCarrier p K m U ∧ ReciprocalCarrier p K m V :=
    hc.elim Or.inl (matrix_carrier_decomposition kp)
  rcases split with w|⟨U,V,cover,hu,hv⟩
  · exact (first W w).trans (by omega)
  have h : H W⊆H U∪H V := by
    intro i hi
    simp only [H,mem_filter,mem_univ,true_and,mem_union] at hi ⊢
    rcases hi with lo|up
    · have := mem_union.mp (cover lo)
      tauto
    · have := mem_union.mp (cover up)
      tauto
  exact (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add (first _ hu) (second _ hv)))

#print axioms mixed_carrier_doubling_mono
#print axioms mixed_pair_capacity
end
end Erdos478.ProjectiveErasures
