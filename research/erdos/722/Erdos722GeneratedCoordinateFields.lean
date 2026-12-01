import Erdos722NextImageDegree
import Erdos722SublineUniquenessDegree

/-! The next-coordinate degree divides h precisely on the subfield of
size |S|^h, when that subfield contains the current coordinate field S. -/
namespace Erdos722.SublineInterpolation
open Polynomial TwoPunctures
variable {K : Type*} [Field K] [Finite K]

theorem subfield_le_size_iff (U T : Subfield K) : U≤T ↔ ∃ j : ℕ,Nat.card T=(Nat.card U)^j := by
  classical
  let : Fintype U := Fintype.ofFinite U
  let : Fintype T := Fintype.ofFinite T
  constructor
  · intro le
    let : Algebra U T := (Subfield.inclusion le).toAlgebra
    exact ⟨_,Module.natCard_eq_pow_finrank (K:=U) (V:=T)⟩
  · rintro ⟨j,size⟩ x hx
    let q := Nat.card T
    have gt : 1<q := Finite.one_lt_card
    have nz : (X^q-X : K[X])≠0 := by
      simpa only [pow_one] using FiniteField.X_pow_card_pow_sub_X_ne_zero K (n:=1) one_ne_zero gt
    apply (subfield_roots T x).mpr
    rw [mem_roots nz,IsRoot.def,eval_sub,eval_pow,eval_X,sub_eq_zero]
    change x^Nat.card T=x
    rw [size,Nat.card_eq_fintype_card]
    exact congrArg Subtype.val (FiniteField.pow_card_pow j (⟨x,hx⟩ : U))

theorem coordinate_field_size (A : Set K) (x : K) :
    Nat.card (Subfield.closure (insert x A))=(Nat.card (Subfield.closure A))^(nextDegree A x) := by
  let : Algebra (Subfield.closure A) (Subfield.closure (insert x A)) := (oldInNew A x).toAlgebra
  exact Module.natCard_eq_pow_finrank

theorem degree_divides_iff_mem (A : Set K) (T : Subfield K) (le : Subfield.closure A≤T)
    {h : ℕ} (size : Nat.card T=(Nat.card (Subfield.closure A))^h) (x : K) :
    nextDegree A x∣h ↔ x∈T := by
  let U := Subfield.closure (insert x A)
  have eq := coordinate_field_size A x
  constructor
  · rintro ⟨j,rfl⟩
    have sub : U≤T := (subfield_le_size_iff U T).mpr ⟨j,by rw [size,pow_mul,←eq]⟩
    exact sub (Subfield.subset_closure (Set.mem_insert x A))
  · intro mem
    have sub : U≤T := Subfield.closure_le.mpr (Set.insert_subset mem (fun _ ha ↦ le (Subfield.subset_closure ha)))
    obtain ⟨j,hj⟩ := (subfield_le_size_iff U T).mp sub
    refine ⟨j,Nat.pow_right_injective (show 1<Nat.card (Subfield.closure A) from Finite.one_lt_card) ?_⟩
    dsimp only
    rw [←size,pow_mul,←eq]
    exact hj

#print axioms subfield_le_size_iff
#print axioms coordinate_field_size
#print axioms degree_divides_iff_mem
end Erdos722.SublineInterpolation
