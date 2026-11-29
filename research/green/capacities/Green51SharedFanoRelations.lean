import Green51SharedFanoDirections

/-! # Binary relations on shared Fano subdivisions -/

namespace Green51SharedRow
open Finset Green53ParityThreshold Green51RetractionBoundary Green51OddSubdivision
open scoped Classical

def lifted (m a:ℕ) (R:Finset J) : Finset (Labels m a) :=
  (R ×ˢ univ).disjSum (if Odd R.card then univ else ∅)

theorem lift_card (m a:ℕ) (R:Finset J) :
    (lifted m a R).card=R.card*(m+1)+(if Odd R.card then a else 0) := by
  by_cases h:Odd R.card <;> simp [lifted,h,card_product,Fintype.card_option]

theorem lift_sum (m a:ℕ) (R:Finset J) :
    (∑ z∈lifted m a R,value m a z)=((∑ j∈R,(j:V),0),0) := by
  rw [lifted,sum_disjSum,segment,short_part]
  apply Prod.ext
  · simp
  · funext i
    simp only [Prod.snd_add,Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,shared,Pi.zero_apply]
    change (R.card:F)*1+(if i∈(if Odd R.card then (univ:Finset (Fin a)) else ∅) then 1 else 0)=0
    by_cases od:Odd R.card
    · simp [od,ZMod.natCast_eq_one_iff_odd.mpr od,show (1+1:F)=0 by decide]
    · have zero : (R.card:F)=0 := (show ∀ c:F,c=0 ∨ c=1 by decide) _ |>.resolve_right
          (fun e => od (ZMod.natCast_eq_one_iff_odd.mp e))
      simp [od,zero]

theorem lift_iff (m a:ℕ) (S:Finset (Labels m a)) :
    (∑ z∈S,value m a z)=0 ↔ ∃ R:Finset J,S=lifted m a R ∧ (∑ j∈R,(j:V))=0 := by
  constructor
  · intro z
    have bs := base_part m a S
    rw [z] at bs
    obtain ⟨rows,zero⟩ := (relation (fun j:J => (j:V)) m S.toLeft).mp bs.symm
    let R := row S.toLeft
    refine ⟨R,?_,zero⟩
    have right : S.toRight=(if Odd R.card then univ else ∅) := by
      have eq := z
      rw [sum_sum_eq_sum_toLeft_add_sum_toRight,rows,segment,short_part] at eq
      ext i
      have val := congrArg (fun x:Space m a => x.2 i) eq
      change ((row S.toLeft).card • shared a+(fun j => if j∈S.toRight then (1:F) else 0)) i=0 at val
      simp only [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,shared] at val
      change (R.card:F)*1+(if i∈S.toRight then 1 else 0)=0 at val
      by_cases od:Odd R.card
      · have one : (R.card:F)=1 := ZMod.natCast_eq_one_iff_odd.mpr od
        have mem : i∈S.toRight := by
          by_contra absent
          simp [one,absent] at val
        simp [od,mem]
      · have no : (R.card:F)=0 := (show ∀ c:F,c=0 ∨ c=1 by decide) _ |>.resolve_right
            (fun e => od (ZMod.natCast_eq_one_iff_odd.mp e))
        have absent : i∉S.toRight := by
          intro mem
          simp [no,mem] at val
        simp [od,absent]
    calc
      S = S.toLeft.disjSum S.toRight := toLeft_disjSum_toRight.symm
      _ = _ := by rw [right,rows];rfl
  · rintro ⟨R,rfl,zero⟩
    rw [lift_sum,zero];rfl

theorem odd_minimum (m a:ℕ) {S:Finset (Labels m a)}
    (odd:Odd S.card) (rel:(∑ z∈S,value m a z)=0) :
    3*(m+1)+a≤S.card := by
  obtain ⟨R,rfl,zero⟩ := (lift_iff m a _).mp rel
  have o:Odd R.card := by
    by_contra e
    rw [lift_card,if_neg e,add_zero,Nat.odd_mul] at odd
    exact e odd.1
  let proj : J ↪ V := Function.Embedding.subtype _
  have threele := fano_circuit.2.2.2 (R.map proj)
    (fun x hx => by obtain ⟨j,_,rfl⟩ := mem_map.mp hx;exact j.property)
    (by simpa using o) (by simpa [proj] using zero)
  rw [fano_counts.2.1,card_map] at threele
  rw [lift_card,if_pos o]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ threele) _
end Green51SharedRow

#print axioms Green51SharedRow.lifted
#print axioms Green51SharedRow.lift_card
#print axioms Green51SharedRow.lift_sum
#print axioms Green51SharedRow.lift_iff
#print axioms Green51SharedRow.odd_minimum
