import Green51SlopePairCells

/-! # Representation counts for a lift by distinct field slopes -/

open Finset
open scoped Classical
namespace Green51SlopeFibres
local notation "F" => ZMod 2
variable {I G K : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [Module F G] [DecidableEq G]
  [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

/-- Number of ordered pairs of distinct slots with the specified label sum. -/
def mass {A V : Type*} [Fintype A] [DecidableEq A] [Add V] [DecidableEq V] (f : A → V) (w : V) : ℕ :=
  ∑ i : A, ∑ j : A, if i≠j ∧ f i+f j=w then 1 else 0

def lineLabel (f : I → G) (s : I → K) (p : I×K) : G×(K×K) := (f p.1,p.2,s p.1*p.2)

omit [Module F G] [CharP K 2] in
theorem mass_expand (f : I → G) (s : I → K) (w : G) (u v : K) :
    mass (lineLabel f s) (w,u,v) =
      ∑ i, ∑ j, if f i+f j=w then cell (decide (i≠j)) (s i) (s j) u v else 0 := by
  classical
  simp only [mass,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases tag : f i+f j=w
  · rw [if_pos tag]
    unfold cell
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    have pair : ((i,x) : I×K) ≠ (j,y) ↔ i≠j ∨ x≠y := by
      rw [ne_eq,Prod.mk.injEq]; tauto
    have tar : lineLabel f s (i,x)+lineLabel f s (j,y)=(w,u,v) ↔ x+y=u ∧ s i*x+s j*y=v := by
      change (f i+f j,x+y,s i*x+s j*y)=(w,u,v) ↔ _
      simp [tag]
    simp only [pair,tar,decide_eq_true_eq]
  · rw [if_neg tag]
    apply sum_eq_zero
    intro x _
    apply sum_eq_zero
    intro y _
    have bad : lineLabel f s (i,x)+lineLabel f s (j,y)≠(w,u,v) := fun eq => tag (congrArg Prod.fst eq)
    simp [bad]

/-- Off the zero base row all multiplicities are preserved. On that row the
increment is one field cardinality on each punctured line that was used. -/
theorem mass_lift (f : I → G) (s : I ↪ K) (w : G) (u v : K) :
    mass (lineLabel f s) (w,u,v) = mass f w +
      if w=0 ∧ u≠0 ∧ ∃ i, s i*u=v then Fintype.card K else 0 := by
  classical
  rw [mass_expand]
  have term (i j : I) :
      (if f i+f j=w then cell (decide (i≠j)) (s i) (s j) u v else 0) =
      (if i≠j ∧ f i+f j=w then 1 else 0) +
        (if j=i ∧ w=0 ∧ u≠0 ∧ s i*u=v then Fintype.card K else 0) := by
    by_cases eq : i=j
    · subst j
      simp [equal_slope,ZModModule.add_self,eq_comm (a:=0) (b:=w)]
      split <;> split <;> simp_all
    · have other := s.injective.ne eq
      by_cases tag : f i+f j=w <;> simp [eq,Ne.symm eq,tag,different_slopes _ _ _ _ other]
  simp_rw [term]
  rw [mass]
  simp only [sum_add_distrib]
  congr 1
  have fold (i : I) : (∑ j:I, if j=i ∧ w=0 ∧ u≠0 ∧ s i*u=v then Fintype.card K else 0) =
      if w=0 ∧ u≠0 ∧ s i*u=v then Fintype.card K else 0 := by
    rw [sum_eq_single i] <;> simp_all
  simp_rw [fold]
  by_cases active : w=0 ∧ u≠0 ∧ ∃ i, s i*u=v
  · obtain ⟨hw,hu,i,hi⟩ := active
    rw [if_pos ⟨hw,hu,i,hi⟩,sum_eq_single i]
    · simp [hw,hu,hi]
    · intro j _ ne
      have diff : s j*u≠v := fun h => ne (s.injective (mul_right_cancel₀ hu (h.trans hi.symm)))
      simp [diff]
    · simp
  · rw [if_neg active]
    exact sum_eq_zero (fun i _ => if_neg (fun h => active ⟨h.1,h.2.1,i,h.2.2⟩))

end Green51SlopeFibres
#print axioms Green51SlopeFibres.mass_expand
#print axioms Green51SlopeFibres.mass_lift
