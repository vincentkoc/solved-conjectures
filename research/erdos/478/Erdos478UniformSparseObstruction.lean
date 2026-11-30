import Erdos478SparseEndpointObstruction
import Erdos478PolynomialExceptionPrimeCount

/-! A single integer for each array of weights covers every permitted support and every bounded endpoint type. -/
namespace Erdos478.SparseCoordinates
open ProgressionErasures Finset Polynomial AffineEndpointSets MultiplicativeErasures PolynomialErasures
open scoped Classical
noncomputable section

def SparseException (s t d T p B : ℕ) : Prop :=
  ∃ (v : Fin (t*s) → EndpointType) (y : Fin (t*s) → ZMod p) (e : Fin t → ℕ) (a : Fin t → Fin s → ℤ),
    (∀ i,v i∈endpointTypes T) ∧ (∀ i,d<(v i).length) ∧
    (∀ i j,i<j → (v i).length^2<(v j).length) ∧ (∀ i,((v i).poly (ZMod p)).IsRoot (y i)) ∧
    Function.Injective e ∧ (∀ i,0<e i) ∧ (∀ i,e i≤d) ∧ (∀ i,a i≠0) ∧
    (∀ i j,(a i j).natAbs≤B) ∧ (momentMatrix e a (endpointRows y)).det=0

theorem sparse_exception_mono {s t d T p B B' : ℕ} (h : B≤B') :
    SparseException s t d T p B → SparseException s t d T p B' := by
  rintro ⟨v,y,e,a,et,lg,sep,rt,inj,pos,sm,row,ht,van⟩
  exact ⟨v,y,e,a,et,lg,sep,rt,inj,pos,sm,row,fun i j => (ht i j).trans h,van⟩

theorem uniform_sparse_obstruction (s t d T : ℕ) :
    ∃ (V : (Fin t → Fin s → ℤ) → ℕ) (C : ℕ),
      (∀ a,(∀ i,a i≠0) → 0<V a) ∧
      (∀ B a,(∀ i j,(a i j).natAbs≤B) → V a≤2^(C*(B+1))) ∧
      ∀ p B,p.Prime → SparseException s t d T p B → ∃ a,
        (∀ i,a i≠0) ∧ (∀ i j,(a i j).natAbs≤B) ∧ p∣V a := by
  let I := {v : Fin (t*s) → ↥(endpointTypes T) //
    (∀ i,d<(v i).val.length) ∧ ∀ i j,i<j → (v i).val.length^2<(v j).val.length}
  let S := {e : Fin t → Fin (d+1) // Function.Injective e ∧ ∀ i,0<(e i).val}
  choose v C pos ht dv using fun h : I × S => endpoint_sparse_obstruction (s:=s) (t:=t)
    (fun i => (h.1.val i).val) h.1.prop.1 h.1.prop.2 (fun j => (h.2.val j).val)
    (Fin.val_injective.comp h.2.prop.1) h.2.prop.2 (fun j => Nat.le_of_lt_succ (h.2.val j).isLt)
  refine ⟨fun a => ∏ i : I × S,v i a,∑ i : I × S,C i,?_,?_,?_⟩
  · exact fun a row => prod_pos (fun i _ => pos i a row)
  · intro B a ha
    calc
      _≤∏ i : I × S,2^(C i*(B+1)) := prod_le_prod' (fun i _ => ht i B a ha)
      _=_ := by rw [prod_pow_eq_pow_sum,←sum_mul]
  · rintro p B pr ⟨w,y,e,a,et,lg,sep,roots,inj,ep,sm,row,hb,van⟩
    let : Fact p.Prime := ⟨pr⟩
    let i : I := ⟨fun j => ⟨w j,et j⟩,lg,sep⟩
    let ex (j : Fin t) : Fin (d+1) := ⟨e j,Nat.lt_succ_of_le (sm j)⟩
    let j : S := ⟨ex,fun _ _ h => inj (congrArg Fin.val h),ep⟩
    exact ⟨a,row,hb,(dv (i,j) p a y roots van).trans (dvd_prod_of_mem (fun h : I × S => v h a) (mem_univ _))⟩

#print axioms sparse_exception_mono
#print axioms uniform_sparse_obstruction
end
end Erdos478.SparseCoordinates
