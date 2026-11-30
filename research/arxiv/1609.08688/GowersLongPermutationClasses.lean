import GowersLongWordFiberBijections
import GowersLongCoordinateWords

/-! # Exact sizes of permuted word families and their projections -/

open Finset
namespace Arxiv.«1609.08688».TypeClasses

noncomputable def wordClass {A : Type*} {k : ℕ} (v : Fin k → A) :
    Finset (Lex (Fin k → A)) := by
  classical
  exact univ.image fun e : Equiv.Perm (Fin k) => toLex (v ∘ e)

theorem mem_wordClass {A : Type*} {k : ℕ} (v : Fin k → A) (u : Lex (Fin k → A)) :
    u ∈ wordClass v ↔ ∃ e : Equiv.Perm (Fin k), ∀ i, v (e i) = ofLex u i := by
  classical
  simp only [wordClass,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨e,rfl⟩
    exact ⟨e,fun _ => rfl⟩
  · rintro ⟨e,he⟩
    exact ⟨e,congrArg toLex (funext he)⟩

noncomputable def wordOfPerm {A : Type*} {k : ℕ} (v : Fin k → A)
    (e : Equiv.Perm (Fin k)) : wordClass v :=
  ⟨toLex (v ∘ e),(mem_wordClass _ _).mpr ⟨e,fun _ => rfl⟩⟩

private theorem wordOfPerm_eq {A : Type*} {k : ℕ} (v : Fin k → A)
    (e : Equiv.Perm (Fin k)) (u : wordClass v) :
    wordOfPerm v e = u ↔ ∀ i, v (e i) = ofLex u.val i := by
  constructor
  · rintro rfl i
    rfl
  · intro h
    exact Subtype.ext (congrArg toLex (funext h))

noncomputable def multiplicityFactor {A : Type*} [Fintype A] [DecidableEq A] {k : ℕ}
    (v : Fin k → A) : ℕ := ∏ a, (Fintype.card {i // v i = a}).factorial

theorem class_count {A : Type*} [Fintype A] [DecidableEq A] {k : ℕ} (v : Fin k → A) :
    (wordClass v).card * multiplicityFactor v = k.factorial := by
  classical
  have fiber (u : wordClass v) :
      Fintype.card {e : Equiv.Perm (Fin k) // wordOfPerm v e = u} = multiplicityFactor v := by
    obtain ⟨e,he⟩ := (mem_wordClass _ _).mp u.property
    rw [Fintype.card_congr (Equiv.subtypeEquivRight fun e => wordOfPerm_eq v e u)]
    unfold multiplicityFactor
    convert label_bijection_count (ofLex u.val) v e he using 1 <;> congr 1 <;> apply Subsingleton.elim
  have total := Fintype.card_congr (Equiv.sigmaFiberEquiv (wordOfPerm v))
  rw [Fintype.card_sigma] at total
  simpa only [fiber,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,
    Fintype.card_perm,Fintype.card_fin,Nat.cast_id] using total

theorem class_projection {A B : Type*} [LinearOrder B] {k : ℕ} (t : A → Fin 3 → B)
    (v : Fin k → A) (j : Fin 3) :
    (wordClass v).image (projection t j) = wordClass (fun i => t (v i) j) := by
  ext u
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    obtain ⟨e,he⟩ := (mem_wordClass _ _).mp hw
    exact (mem_wordClass _ _).mpr ⟨e,fun i => congrArg (fun a => t a j) (he i)⟩
  · intro h
    obtain ⟨e,he⟩ := (mem_wordClass _ _).mp h
    refine mem_image.mpr ⟨(wordOfPerm v e).val,(wordOfPerm v e).property,?_⟩
    exact congrArg toLex (funext he)

end Arxiv.«1609.08688».TypeClasses

#print axioms Arxiv.«1609.08688».TypeClasses.mem_wordClass
#print axioms Arxiv.«1609.08688».TypeClasses.class_count
#print axioms Arxiv.«1609.08688».TypeClasses.class_projection
