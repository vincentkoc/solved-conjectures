import Green33FlatSupportEquality
import Green33ReflectedRowParity

/-! Turn equality of the weighted support estimate into an integer condition
on the ordered sum rows of the support. -/
namespace Green33SupportProfile
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem uniform_row_count (S : Finset G) (w : G→ℝ) (b : ℝ)
    (inside : ∀ x∈S,w x=b) (outside : ∀ x∉S,w x=0) (z:G) :
    row w z=(reflectedRow S z).card*b^2 := by
  calc
    _ = ∑ x:G,if x∈reflectedRow S z then b^2 else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases h:x∈S <;> by_cases e:z-x∈S <;>
        simp only [reflectedRow,mem_filter,h,e,and_self,
          and_false,false_and,if_true,if_false] <;>
        first | rw [inside x h,inside _ e,sq] | simp [outside x h] | simp [outside _ e]
    _ = _ := by simp

omit [AddCommGroup G] in
theorem uniform_square_count (S : Finset G) (w : G→ℝ) (b : ℝ)
    (inside : ∀ x∈S,w x=b) (outside : ∀ x∉S,w x=0) :
    (∑ x,w x^2)=S.card*b^2 := by
  have eq (x:G) : w x^2=if x∈S then b^2 else 0 :=
    by by_cases h:x∈S <;> simp [h,inside,outside]
  simp [eq]

theorem optimal_rows [Nontrivial G] (S : Finset G) (w : G→ℝ) (t : ℝ) (tp : 0<t)
    (onS : ∀ x∉S,w x=0) (sp : 0<S.card) (floor : ∀ z,t≤row w z)
    (tight : (S.card:ℝ)*((Fintype.card G:ℝ)-1)*t=((S.card:ℝ)-1)*(∑ x,w x)^2) :
    ∃ c:G, ∃ L:ℕ, (reflectedRow S c).card=S.card ∧ ∀ z,z≠c → (reflectedRow S z).card=L := by
  obtain ⟨b,inside,c,away,full⟩:=equality_structure S w t onS sp floor tight
  have rows:=uniform_row_count S w b inside onS
  have bpos : b^2≠0 := by
    intro h
    have e:=floor c
    rw [rows c,h,mul_zero] at e
    linarith
  rw [rows c,uniform_square_count S w b inside onS] at full
  have cr : (reflectedRow S c).card=S.card := by exact_mod_cast mul_right_cancel₀ bpos full
  obtain ⟨a,ne⟩:=exists_ne c
  refine ⟨c,(reflectedRow S a).card,cr,fun z nz=>?_⟩
  have eq:row w z=row w a := (away z nz).trans (away a ne).symm
  rw [rows z,rows a] at eq
  exact_mod_cast mul_right_cancel₀ bpos eq

#print axioms uniform_row_count
#print axioms uniform_square_count
#print axioms optimal_rows
end Green33SupportProfile
