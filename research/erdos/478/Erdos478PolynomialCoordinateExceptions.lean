import Erdos478PolynomialEndpointObstructions

/-! All bounded endpoint types and both relation tests are covered by one integer for each pair of coefficient vectors. -/
namespace Erdos478.PolynomialErasures
open ProgressionErasures Finset Polynomial
open scoped Classical
noncomputable section

def CoordinateException (s T d p H B : ℕ) : Prop :=
  ∃ (t : Fin s → EndpointType) (y : Fin s → ZMod p) (c : Fin (d+1) → ℤ) (a : Fin s → ℤ) (word : Bool),
    (∀ i,t i∈endpointTypes T) ∧ (∀ i,6≤(t i).length ∧ 2*d<(t i).length) ∧
    (∀ i j,i<j → (t i).length^2<(t j).length) ∧ (∀ i,((t i).poly (ZMod p)).IsRoot (y i)) ∧
    0<(coefficientsPoly c).natDegree ∧ (∀ j,(c j).natAbs≤H) ∧ a≠0 ∧ (∀ i,(a i).natAbs≤B) ∧
    relationValue word a (fun i => coordinateValue c (y i))=0

theorem coordinate_exception_mono {s T d p H B H' B' : ℕ} (hH : H≤H') (hB : B≤B') :
    CoordinateException s T d p H B → CoordinateException s T d p H' B' := by
  rintro ⟨t,y,c,a,w,eligible,large,sep,roots,pos,height,nz,small,eq⟩
  exact ⟨t,y,c,a,w,eligible,large,sep,roots,pos,fun i => (height i).trans hH,nz,fun i => (small i).trans hB,eq⟩

theorem uniform_coordinate_obstruction (s T d : ℕ) :
    ∃ (V : (Fin (d+1) → ℤ) → (Fin s → ℤ) → ℕ) (C : ℕ),
      (∀ c a,0<(coefficientsPoly c).natDegree → a≠0 → 0<V c a) ∧
      (∀ h B c a,(∀ j,(c j).natAbs≤2^h) → (∀ i,(a i).natAbs≤B) → V c a≤2^(C*(B+1)*(h+1))) ∧
      ∀ p H B,p.Prime → CoordinateException s T d p H B → ∃ c a,
        0<(coefficientsPoly c).natDegree ∧ (∀ j,(c j).natAbs≤H) ∧ a≠0 ∧ (∀ i,(a i).natAbs≤B) ∧ p∣V c a := by
  let I := {t : Fin s → ↥(endpointTypes T) //
    (∀ i,6≤(t i).val.length ∧ 2*d<(t i).val.length) ∧ ∀ i j,i<j → (t i).val.length^2<(t j).val.length}
  choose v C pos ht dv using fun t : I => endpoint_coordinate_obstruction
    (fun i => (t.val i).val) t.prop.1 t.prop.2
  let J := I × Bool
  refine ⟨fun c a => ∏ j : J,v j.1 j.2 c a,∑ j : J,C j.1,?_,?_,?_⟩
  · intro c a positive nz
    exact prod_pos (fun j _ => pos j.1 j.2 c a positive nz)
  · intro h B c a hv ha
    calc
      _≤∏ j : J,2^(C j.1*(B+1)*(h+1)) := prod_le_prod' (fun j _ => ht j.1 h B c a j.2 hv ha)
      _=_ := by rw [prod_pow_eq_pow_sum,←sum_mul,←sum_mul]
  · rintro p H B pr ⟨t,y,c,a,word,eligible,large,sep,roots,positive,hc,nz,ha,eq⟩
    let : Fact p.Prime := ⟨pr⟩
    let j : J := ⟨⟨fun i => ⟨t i,eligible i⟩,large,sep⟩,word⟩
    exact ⟨c,a,positive,hc,nz,ha,(dv j.1 p c a y word roots eq).trans
      (dvd_prod_of_mem (fun z : J => v z.1 z.2 c a) (mem_univ j))⟩

#print axioms CoordinateException
#print axioms coordinate_exception_mono
#print axioms uniform_coordinate_obstruction
end
end Erdos478.PolynomialErasures
