import Erdos478MixedCoordinateGridRelation
import Erdos478BoundedProgressionTriples

/-! Short relations bound how many collision pairs a polynomial preimage of a small-doubling set can meet. -/
namespace Erdos478.PolynomialErasures
open PrimeSpacing ProgressionErasures Finset
open scoped Pointwise Classical
noncomputable section

theorem long_selected_indices {n s L : ℕ} (k : Fin n → ℕ) (inc : StrictMono k) (E : Finset (Fin n))
    (enough : s+L ≤ E.card) : ∃ g : Fin s → Fin n,StrictMono g ∧ ∀ i,g i∈E ∧ L ≤ k (g i) := by
  let F := E.filter fun i => L ≤ k i
  have low : (E.filter (fun i => ¬L ≤ k i)).card ≤ L := by
    simpa only [card_range] using (card_le_card_of_injOn k (t:=range L) (fun i hi =>
      mem_range.mpr (lt_of_not_ge (mem_filter.mp hi).2)) (fun _ _ _ _ eq => inc.injective eq))
  have count := E.card_filter_add_card_filter_not (fun i => L ≤ k i)
  have fit : s ≤ F.card := by dsimp [F];omega
  let g (i : Fin s) := F.orderEmbOfFin rfl (i.castLE fit)
  refine ⟨g,fun i j h => (F.orderEmbOfFin rfl).strictMono (show i.castLE fit<j.castLE fit from h),?_⟩
  intro i
  exact mem_filter.mp (F.orderEmbOfFin_mem rfl (i.castLE fit))

def PolynomialCarrier (p K m d a h : ℕ) (W : Finset ℕ) : Prop :=
  ∃ (v : Fin (d+1) → ℤ) (C : Finset (ZMod p)),0<(coefficientsPoly v).natDegree ∧
    (∀ j,(v j).natAbs^h ≤ p^a) ∧ ((C+C).card ≤ K*C.card ∨ (C*C).card ≤ K*C.card) ∧
    C.card^(m+1) ≤ p^m ∧ ∀ y∈W,coordinateValue v (y:ZMod p)∈C

theorem polynomial_pair_capacity {p K m d a h q s u n T B : ℕ} [Fact p.Prime]
    (x k : Fin n → ℕ) (pairs : ∀ i,Collision p (x i) (k i)) (cap : ∀ i,k i ≤ T)
    (sq : ∀ i j,i<j → (k i)^2<k j) (sp : 0<s) (hp : 0<h) (cal : h*u=q*a)
    (dim : (2*K)^4+1 ≤ s) (gap : q*m+1 ≤ (s-((2*K)^4+1))*(m+1))
    (bp : 0<B) (root : p ≤ B^q) (high : ((s+1)^((2*K)^4+1)*(2*K)^2)^(m+1) ≤ B)
    (clear : ¬CoordinateException s T d p (B^u) B) {W : Finset ℕ} (carrier : PolynomialCarrier p K m d a h W) :
    (univ.filter (fun i => x i∈W ∨ x i+k i∈W)).card ≤ s+(2*d+6) := by
  by_contra! many
  let E := univ.filter (fun i => x i∈W ∨ x i+k i∈W)
  have inc : StrictMono k := fun i j lt => (Nat.le_self_pow (by decide : 2≠0) (k i)).trans_lt (sq i j lt)
  obtain ⟨g,strict,hit⟩ := long_selected_indices k inc E (s:=s) (L:=2*d+6) many.le
  have chooseEnd (i : Fin s) : ∃ y∈W,y=x (g i) ∨ y=x (g i)+k (g i) := by
    rcases (mem_filter.mp (hit i).1).2 with h|h
    · exact ⟨_,h,Or.inl rfl⟩
    · exact ⟨_,h,Or.inr rfl⟩
  choose y inside side using chooseEnd
  choose t eligible degree roots using fun i => endpoint_root Fact.out (pairs (g i)) (cap (g i)) (side i)
  obtain ⟨v,C,pos,hv,small,size,contains⟩ := carrier
  have hsmall (j) : (v j).natAbs ≤ B^u := by
    apply le_of_pow_le_pow_left₀ hp.ne' (Nat.zero_le _)
    calc
      _ ≤ p^a := hv j
      _ ≤ (B^q)^a := Nat.pow_le_pow_left root _
      _=(B^u)^h := by rw [←pow_mul,←pow_mul,←cal,Nat.mul_comm h u]
  obtain ⟨w,mode,nz,sm,rel⟩ := short_relation_in_carrier bp sp C small
    (calibrated_grid_fits bp sp dim gap root high size) (fun i => coordinateValue v (y i:ZMod p))
    (fun i => contains _ (inside i))
  apply clear
  exact ⟨t,fun i => (y i:ZMod p),v,w,mode,eligible,fun i => by rw [degree];have := (hit i).2;omega,
    fun i j h => by rw [degree,degree];exact sq _ _ (strict h),roots,pos,hsmall,nz,sm,rel⟩

#print axioms long_selected_indices
#print axioms PolynomialCarrier
#print axioms polynomial_pair_capacity
end
end Erdos478.PolynomialErasures
