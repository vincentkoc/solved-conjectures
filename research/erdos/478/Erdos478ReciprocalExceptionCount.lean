import Erdos478ReciprocalEndpointObstruction
import Erdos478PolynomialExceptionPrimeCount

/-! Uniform prime-divisor counts over reciprocal weights and separated endpoint types. -/
namespace Erdos478.ProjectiveErasures
open ProgressionErasures Finset Polynomial AffineEndpointSets MultiplicativeErasures PolynomialErasures
open scoped Classical
noncomputable section

def ReciprocalException (s T p B : ℕ) : Prop :=
  ∃ (e : Fin (s+s) → EndpointType) (y : Fin (s+s) → ZMod p) (a b : Fin s → ℤ),
    (∀ i,e i∈endpointTypes T) ∧ (∀ i,s+1<(e i).length) ∧
    (∀ i j,i<j → (e i).length^2<(e j).length) ∧ (∀ i,((e i).poly (ZMod p)).IsRoot (y i)) ∧
    a≠0 ∧ b≠0 ∧ (∀ i,(a i).natAbs≤B) ∧ (∀ i,(b i).natAbs≤B) ∧ CommonParameter a b y

theorem reciprocal_exception_mono {s T p B B' : ℕ} (h : B≤B') :
    ReciprocalException s T p B → ReciprocalException s T p B' := by
  rintro ⟨e,y,a,b,et,lg,sep,r,na,nb,ha,hb,v⟩
  exact ⟨e,y,a,b,et,lg,sep,r,na,nb,fun i => (ha i).trans h,fun i => (hb i).trans h,v⟩

theorem uniform_reciprocal_obstruction (s T : ℕ) :
    ∃ (V : (Fin s → ℤ) → (Fin s → ℤ) → ℕ) (C : ℕ),
      (∀ a b,a≠0 → b≠0 → 0<V a b) ∧
      (∀ B a b,(∀ i,(a i).natAbs≤B) → (∀ j,(b j).natAbs≤B) → V a b≤2^(C*(B+1))) ∧
      ∀ p B,p.Prime → ReciprocalException s T p B → ∃ a b,a≠0 ∧ b≠0 ∧
        (∀ i,(a i).natAbs≤B) ∧ (∀ j,(b j).natAbs≤B) ∧ p∣V a b := by
  let I := {e : Fin (s+s) → ↥(endpointTypes T) //
    (∀ i,s+1<(e i).val.length) ∧ ∀ i j,i<j → (e i).val.length^2<(e j).val.length}
  choose v C pos ht dv using fun e : I => reciprocal_endpoint_obstruction (s:=s) (t:=s)
    (fun i => (e.val i).val) e.prop.1 e.prop.2
  refine ⟨fun a b => ∏ i : I,v i a b,∑ i : I,C i,?_,?_,?_⟩
  · exact fun a b na nb => prod_pos (fun i _ => pos i a b na nb)
  · intro B a b ha hb
    calc
      _≤∏ i : I,2^(C i*(B+1)) := prod_le_prod' (fun i _ => ht i B a b ha hb)
      _=_ := by rw [prod_pow_eq_pow_sum,←sum_mul]
  · rintro p B pr ⟨e,y,a,b,et,lg,sep,r,na,nb,ha,hb,van⟩
    let : Fact p.Prime := ⟨pr⟩
    let i : I := ⟨fun j => ⟨e j,et j⟩,lg,sep⟩
    exact ⟨a,b,na,nb,ha,hb,(dv i p a b na y r van).trans (dvd_prod_of_mem (fun j : I => v j a b) (mem_univ i))⟩

theorem reciprocal_exception_prime_count (s T : ℕ) : ∃ C : ℕ,∀ B (P : Finset ℕ),
    (∀ p∈P,p.Prime ∧ ReciprocalException s T p B) → P.card≤C*(B+1)^(2*s+1) := by
  obtain ⟨V,C,pos,ht,dv⟩ := uniform_reciprocal_obstruction s T
  refine ⟨2^(2*s)*(2*C),?_⟩
  intro B P all
  let W := weightsBox s B
  let E := W ×ˢ W
  have cover : P⊆E.biUnion (fun u => (V u.1 u.2).primeFactors) := by
    intro p hp
    obtain ⟨pr,ex⟩ := all p hp
    obtain ⟨a,b,na,nb,ha,hb,divides⟩ := dv p B pr ex
    exact mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨(mem_weights_height _).mpr ha,(mem_weights_height _).mpr hb⟩,
      Nat.mem_primeFactors.mpr ⟨pr,divides,(pos a b na nb).ne'⟩⟩
  have bound (u) (hu : u∈E) : (V u.1 u.2).primeFactors.card≤2*C*(B+1) := by
    by_cases zero : V u.1 u.2=0
    · simp [zero]
    obtain ⟨ha,hb⟩ := mem_product.mp hu
    exact (prime_factor_count (Nat.pos_of_ne_zero zero)
      (ht B u.1 u.2 ((mem_weights_height _).mp ha) ((mem_weights_height _).mp hb))).trans_eq (by ring)
  have box : W.card≤2^s*(B+1)^s := by
    dsimp only [W]
    rw [weightsBox,Fintype.card_piFinset_const,Int.card_Icc,←mul_pow]
    apply Nat.pow_le_pow_left
    omega
  calc
    _≤(E.biUnion (fun u => (V u.1 u.2).primeFactors)).card := card_le_card cover
    _≤∑ u∈E,(V u.1 u.2).primeFactors.card := card_biUnion_le
    _≤∑ _u∈E,2*C*(B+1) := sum_le_sum bound
    _=E.card*(2*C*(B+1)) := by simp
    _≤(2^s*(B+1)^s)*(2^s*(B+1)^s)*(2*C*(B+1)) := by
      rw [show E.card=W.card*W.card from card_product ..]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul box box)
    _=_ := by simp only [pow_succ,two_mul,pow_add];ring

#print axioms reciprocal_exception_mono
#print axioms uniform_reciprocal_obstruction
#print axioms reciprocal_exception_prime_count
end
end Erdos478.ProjectiveErasures
