import Green33CoverCountingWords
import Mathlib.Data.Fintype.Perm

/-! Uniform counting of sets by all orderings, split into a prefix and a suffix. -/
open Finset
namespace Green33CoverCounting
variable {G : Type*} [Fintype G] [DecidableEq G]

/-- Every set is counted exactly once per ordering of its elements, even though
the admissible suffix words may overcount possibilities. -/
theorem ordered_sets_bound {s r : ℕ} (F : Finset (Finset G))
    (sizes : ∀ A∈F, A.card=s+r) (W : (Fin s→G)→Finset (Fin r→G))
    (admissible : ∀ A∈F, ∀ e : (Fin s ⊕ Fin r) ≃ A,
      (fun j => (e (.inr j)).val) ∈ W (fun i => (e (.inl i)).val)) :
    F.card*(s+r).factorial ≤ ∑ u, (W u).card := by
  classical
  let I := Fin s ⊕ Fin r
  let source := Σ A : F, I ≃ A.val
  let target := Σ u : Fin s→G, W u
  let code (z : source) : target := ⟨fun i => (z.2 (.inl i)).val,
    ⟨fun j => (z.2 (.inr j)).val,admissible z.1.val z.1.property z.2⟩⟩
  have inj : Function.Injective code := by
    rintro ⟨A,e⟩ ⟨B,f⟩ eq
    have left (i : Fin s) : (e (.inl i)).val = (f (.inl i)).val :=
      congrArg (fun z : target => z.1 i) eq
    have right (j : Fin r) : (e (.inr j)).val = (f (.inr j)).val :=
      congrArg (fun z : target => z.2.val j) eq
    have same (z : I) : (e z).val = (f z).val := by cases z with | inl i => exact left i | inr j => exact right j
    have eqAB : A=B := by
      apply Subtype.ext
      ext a
      constructor
      · intro ha
        obtain ⟨z,hz⟩ := e.surjective ⟨a,ha⟩
        have h : (f z).val = a := (same z).symm.trans (congrArg Subtype.val hz)
        exact h ▸ (f z).property
      · intro ha
        obtain ⟨z,hz⟩ := f.surjective ⟨a,ha⟩
        have h : (e z).val = a := (same z).trans (congrArg Subtype.val hz)
        exact h ▸ (e z).property
    subst B
    have heq : e=f := Equiv.ext fun z => Subtype.ext (same z)
    subst f
    rfl
  have cardI : Fintype.card I=s+r := by simp [I]
  have count (A : F) : Fintype.card (I ≃ A.val) = (s+r).factorial := by
    let e : I ≃ A.val := Fintype.equivOfCardEq (by rw [cardI,Fintype.card_coe,sizes _ A.property])
    rw [Fintype.card_equiv e,cardI]
  have c := Fintype.card_le_of_injective _ inj
  simpa only [source,target,Fintype.card_sigma,count,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id] using c

#print axioms ordered_sets_bound
end Green33CoverCounting
