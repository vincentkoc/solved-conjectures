import Erdos478SeparatedWordObstruction
import Erdos478BoundedProgressionTriples

/-! A single arithmetic function controls all choices of bounded gap
lengths, shifts and labelled endpoints at each coefficient vector. -/
namespace Erdos478.MultiplicativeErasures
open ProgressionErasures Finset Polynomial
open scoped Classical
noncomputable section

def ShortRelation (s K p B : ℕ) : Prop :=
  ∃ (t : Fin s → EndpointType) (y : Fin s → ZMod p) (a : Fin s → ℤ),
    (∀ i,t i∈endpointTypes K) ∧ (∀ i,6≤(t i).length) ∧
    (∀ i j,i<j → (t i).length^2<(t j).length) ∧
    (∀ i,((t i).poly (ZMod p)).IsRoot (y i)) ∧ a≠0 ∧
    (∀ i,(a i).natAbs≤B) ∧ WordRelation a y

theorem uniform_word_obstruction (s K : ℕ) :
    ∃ (V : (Fin s → ℤ) → ℕ) (C : ℕ),0<C ∧ (∀ a,a≠0 → 0<V a) ∧
      (∀ B a,(∀ i,(a i).natAbs≤B) → V a≤C^(B+1)) ∧
      ∀ p B,p.Prime → ShortRelation s K p B →
        ∃ a : Fin s → ℤ,a≠0 ∧ (∀ i,(a i).natAbs≤B) ∧ p∣V a := by
  let I := {t : Fin s → ↥(endpointTypes K) //
    (∀ i,6≤(t i).val.length) ∧ ∀ i j,i<j → (t i).val.length^2<(t j).val.length}
  choose v c cp pos ht dv using fun t : I => gap_word_obstruction
    (fun i => (t.val i).val) t.prop.1 t.prop.2
  refine ⟨fun a => ∏ t : I,v t a,∏ t : I,c t,prod_pos (fun t _ => cp t),?_,?_,?_⟩
  · exact fun a nz => prod_pos (fun t _ => pos t a nz)
  · intro B a h
    rw [←Finset.prod_pow]
    exact prod_le_prod' (fun t _ => ht t B a h)
  · rintro p B pr ⟨t,y,a,inside,large,sep,roots,nz,h,eq⟩
    let : Fact p.Prime := ⟨pr⟩
    let j : I := ⟨fun i => ⟨t i,inside i⟩,large,sep⟩
    exact ⟨a,nz,h,(dv j p a y roots eq).trans (dvd_prod_of_mem _ (mem_univ j))⟩

#print axioms uniform_word_obstruction
end
end Erdos478.MultiplicativeErasures
