import Green53UniformFiniteSamples

/-! # Products of independent uniform tests -/

open scoped Pointwise

open Finset
namespace Green53MedianQuotientThreshold
open scoped Classical

theorem mass_ext {Ω : Type*} [Fintype Ω] {P Q : Ω→Prop} (hp : ∀ x,P x ↔ Q x) :
    mass P=mass Q := by rw [show P=Q by funext x; exact propext (hp x)]

theorem mass_instances {Ω : Type*} (D E : Fintype Ω) {P Q : Ω→Prop} (hp : ∀ x,P x ↔ Q x) :
    @mass Ω D P=@mass Ω E Q := by
  cases Subsingleton.elim D E
  exact @mass_ext Ω D P Q hp

theorem mass_mono {Ω : Type*} [Fintype Ω] {P Q : Ω→Prop} (hp : ∀ x,P x → Q x) :
    mass P≤ mass Q := by
  unfold mass
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (show univ.filter P⊆univ.filter Q from
    fun x hx => mem_filter.mpr ⟨mem_univ _,hp x (mem_filter.mp hx).2⟩)

theorem mass_equiv {Ω Λ : Type*} [Fintype Ω] [Fintype Λ] [Nonempty Ω] [Nonempty Λ]
    (f : Ω≃Λ) (P : Λ→Prop) : mass (fun x => P (f x))=mass P := by
  apply mass_pull f 1
  intro y
  have eqn : (univ.filter fun x => f x=y)={f.symm y} := by ext x; simp [←f.eq_symm_apply]
  rw [eqn,card_singleton]

theorem mass_finset {Ω : Type*} [Fintype Ω] (P : Ω→Prop) (S : Finset Ω) (h : ∀ x,x∈S ↔ P x) :
    mass P=(S.card:ℝ)/Fintype.card Ω := by
  unfold mass
  congr 2
  apply congrArg Finset.card
  ext x
  simp [h]

theorem mass_trials {Ω J : Type*} [Fintype Ω] [Fintype J] [DecidableEq J] (P : Ω→Prop) :
    mass (fun w : J→Ω => ∀ j,P (w j))=(mass P)^Fintype.card J := by
  classical
  have eqn : (univ.filter fun w : J→Ω => ∀ j,P (w j))=Fintype.piFinset (fun _ : J => univ.filter P) := by
    ext w; simp [Fintype.mem_piFinset]
  rw [mass_finset _ (Fintype.piFinset fun _ : J => univ.filter P) (fun x => by rw [←eqn]; simp),mass_finset P (univ.filter P) (by simp)]
  simp [Fintype.card_piFinset,Fintype.card_pi,div_pow]

theorem mass_pair {Ω Λ : Type*} [Fintype Ω] [Fintype Λ] (P : Ω→Prop) (Q : Λ→Prop) :
    mass (fun x : Ω×Λ => P x.1 ∧ Q x.2)=mass P*mass Q := by
  classical
  have eqn : (univ.filter fun x : Ω×Λ => P x.1 ∧ Q x.2)=(univ.filter P)×ˢ(univ.filter Q) := by
    ext x; simp
  rw [mass_finset _ ((univ.filter P)×ˢ(univ.filter Q)) (fun x => by rw [←eqn]; simp),mass_finset P (univ.filter P) (by simp),
    mass_finset Q (univ.filter Q) (by simp),card_product,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
  ring

theorem word_pair {Ω Λ J : Type*} [Fintype Ω] [Fintype Λ] [Fintype J] [DecidableEq J] [Nonempty Ω] [Nonempty Λ]
    (P : (J→Ω)→Prop) (Q : (J→Λ)→Prop) :
    mass (fun w : J→Ω×Λ => P (fun j => (w j).1) ∧ Q (fun j => (w j).2))=mass P*mass Q := by
  let e := Equiv.arrowProdEquivProdArrow J (fun _ => Ω) (fun _ => Λ)
  exact (mass_equiv e (fun x => P x.1 ∧ Q x.2)).trans (mass_pair P Q)

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.mass_ext
#print axioms Green53MedianQuotientThreshold.mass_mono
#print axioms Green53MedianQuotientThreshold.mass_equiv
#print axioms Green53MedianQuotientThreshold.mass_trials
#print axioms Green53MedianQuotientThreshold.mass_pair
#print axioms Green53MedianQuotientThreshold.word_pair
#print axioms Green53MedianQuotientThreshold.mass_finset
#print axioms Green53MedianQuotientThreshold.mass_instances
