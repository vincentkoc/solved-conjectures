import Green51DifferencePairFibers

/-! # Pairing a finite domain along a fixed-point-free involution -/

open scoped Pointwise

open Finset
namespace Green51TypicalGraphDoubles
open scoped Classical

theorem involution_chart {X : Type*} [Fintype X] (τ : X → X) (sq : Function.Involutive τ)
    (free : ∀ x, τ x≠x) : ∃ R : Finset X, ∃ E : (↥R × Bool) ≃ X,
      (∀ r, E (r,true)=τ (E (r,false))) ∧ R.card*2=Fintype.card X := by
  classical
  let key := Fintype.equivFin X
  let R := univ.filter fun x => key x < key (τ x)
  let f : ↥R × Bool → X := fun p => if p.2 then τ p.1.val else p.1.val
  have lo (r : ↥R) : key r.val < key (τ r.val) := (mem_filter.mp r.property).2
  have sep (r s : ↥R) : r.val≠τ s.val := by
    intro eq
    have h := lo r
    rw [eq,sq] at h
    exact (not_lt_of_ge (lo s).le) h
  have inj : Function.Injective f := by
    rintro ⟨r,b⟩ ⟨s,c⟩ eq
    cases b <;> cases c <;> simp only [f,Bool.false_eq_true,if_false,if_true] at eq ⊢
    · exact Prod.ext (Subtype.ext eq) rfl
    · exact (sep r s eq).elim
    · exact (sep s r eq.symm).elim
    · exact Prod.ext (Subtype.ext (sq.injective eq)) rfl
  have onto : Function.Surjective f := by
    intro x
    by_cases h : key x < key (τ x)
    · exact ⟨(⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩,false),rfl⟩
    · have other : key (τ x) < key x := lt_of_le_of_ne (le_of_not_gt h) (fun eq => free x (key.injective eq))
      have small : τ x ∈ R := mem_filter.mpr ⟨mem_univ _,by simpa only [sq x] using other⟩
      exact ⟨(⟨τ x,small⟩,true),sq x⟩
  let E := Equiv.ofBijective f ⟨inj,onto⟩
  exact ⟨R,E,(fun _ => rfl),by simpa using Fintype.card_congr E⟩

theorem additive_chart {X : Type*} [Fintype X] [AddCommGroup X] [Module (ZMod 2) X]
    {a : X} (ha : a≠0) : ∃ R : Finset X, ∃ E : (↥R × Bool) ≃ X,
      (∀ r, E (r,true)=E (r,false)+a) ∧ R.card*2=Fintype.card X := by
  apply involution_chart (· + a)
  · intro x
    change (x+a)+a=x
    rw [add_assoc,ZModModule.add_self,add_zero]
  · intro x
    simpa using ha

end Green51TypicalGraphDoubles

#print axioms Green51TypicalGraphDoubles.involution_chart
#print axioms Green51TypicalGraphDoubles.additive_chart
