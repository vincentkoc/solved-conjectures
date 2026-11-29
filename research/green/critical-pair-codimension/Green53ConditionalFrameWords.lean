import Green53IndependentArrayTests

/-! # Uniform probabilities conditioned on a finite support -/

open scoped Pointwise

open Finset Green53MedianQuotientThreshold
namespace Green53CriticalPairCodimension
open scoped Classical

theorem support_mass_lower {Λ : Type*} [Fintype Λ] [Nonempty Λ] (A : Finset Λ) (live : A.Nonempty)
    (P : Λ→Prop) (inside : ∀ x,P x → x∈A) : mass P≤ mass (fun x : A => P x.val) := by
  classical
  let S := univ.filter P
  let T := univ.filter (fun x : A => P x.val)
  have inj : S.card≤T.card := by
    let f (x : Λ) : A := if h : x∈A then ⟨x,h⟩ else ⟨live.choose,live.choose_spec⟩
    have val {x : Λ} (hx : x∈S) : (f x).val=x := by simp [f,inside x (mem_filter.mp hx).2]
    apply card_le_card_of_injOn f (fun x hx => mem_filter.mpr ⟨mem_univ _,(val hx).symm ▸ (mem_filter.mp hx).2⟩)
    intro x hx y hy eqn
    simpa only [val hx,val hy] using congrArg Subtype.val eqn
  rw [mass_finset _ S (by simp [S]),mass_finset _ T (by simp [T]),Fintype.card_coe]
  apply div_le_div₀ (by positivity) (by exact_mod_cast inj) (by exact_mod_cast card_pos.mpr live)
  exact_mod_cast A.card_le_univ

theorem orbit_law {Ω Λ : Type*} [Fintype Ω] [Fintype Λ] [Nonempty Ω] [Nonempty Λ]
    (f : Ω→Λ) (A : Finset Λ) (support : ∀ x,f x∈A)
    (move : ∀ u∈A,∀ v∈A, ∃ e : Ω≃Ω,∀ x,(f x=u ↔ f (e x)=v))
    (P : Λ→Prop) (inside : ∀ x,P x → x∈A) : mass P≤ mass (fun x => P (f x)) := by
  classical
  let g (x : Ω) : A := ⟨f x,support x⟩
  let y := Classical.arbitrary Ω
  letI : Nonempty A := ⟨g y⟩
  let a := g y
  let C := (univ.filter fun x => g x=a).card
  have size (b : A) : (univ.filter fun x => g x=b).card=C := by
    obtain ⟨e,he⟩ := move b.val b.property a.val a.property
    apply card_bij' (fun x _ => e x) (fun x _ => e.symm x)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,Subtype.ext ((he x).mp (congrArg Subtype.val (mem_filter.mp hx).2))⟩
    · intro x hx
      apply mem_filter.mpr; refine ⟨mem_univ _,Subtype.ext ?_⟩
      exact (he (e.symm x)).mpr (by rw [e.apply_symm_apply]; exact congrArg Subtype.val (mem_filter.mp hx).2)
    · simp
    · simp
  have lower := support_mass_lower A ⟨(f y),support y⟩ P inside
  apply lower.trans_eq
  symm
  apply mass_pull g C _ (fun z => P z.val)
  intro w
  convert size w using 1
  congr 1
  ext x
  simp

end Green53CriticalPairCodimension

#print axioms Green53CriticalPairCodimension.support_mass_lower
#print axioms Green53CriticalPairCodimension.orbit_law
