import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! Translation by one and multiplication by a primitive scalar
determine the field structure of a normalized bijection. -/
namespace Erdos722.ScalarGraphTests
variable {S F : Type*} [Field S] [Field F]

theorem primitive_scalar [Fintype S] : ∃ g : S,g≠0 ∧ ∀ x : S,x≠0 → ∃ n : ℕ,g^n=x := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=Sˣ)
  refine ⟨g.val,g.ne_zero,?_⟩
  intro x hx
  obtain ⟨n,eq⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 x hx))
  exact ⟨n,congrArg Units.val eq⟩

theorem two_graph_isomorphism (e : S ≃ F) (zero : e 0=0) (one : e 1=1) (g : S)
    (gen : ∀ x : S,x≠0 → ∃ n : ℕ,g^n=x) (shift : ∀ x : S,e (x+1)=e x+1)
    (scale : ∀ x : S,e (g*x)=e g*e x) : ∃ σ : S ≃+* F,∀ x,σ x=e x := by
  have iterate (n : ℕ) (x : S) : e (g^n*x)=(e g)^n*e x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_succ',mul_assoc,scale,ih,mul_assoc]
  have mul (x y : S) : e (x*y)=e x*e y := by
    by_cases z : x=0
    · simp [z,zero]
    obtain ⟨n,rfl⟩ := gen x z
    have power := iterate n 1
    simp only [mul_one,one] at power
    rw [iterate,power]
  have add (x y : S) : e (x+y)=e x+e y := by
    by_cases z : y=0
    · simp [z,zero]
    have xy : y*(x/y)=x := by field_simp
    have eq : x+y=y*(x/y+1) := by rw [mul_add,xy,mul_one]
    rw [eq,mul,shift,mul_add,mul_one,←mul,xy]
  exact ⟨{toEquiv:=e,map_mul':=mul,map_add':=add},fun _ ↦ rfl⟩

end Erdos722.ScalarGraphTests

#print axioms Erdos722.ScalarGraphTests.primitive_scalar
#print axioms Erdos722.ScalarGraphTests.two_graph_isomorphism
