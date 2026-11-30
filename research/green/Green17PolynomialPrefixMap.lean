import Green17OrderedDirectionCount
import Green17TranslatedPolynomials

/-! # Restricting and extending a family by an initial block of coordinates -/

namespace Green17PolynomialPrefixMap

open Finset MvPolynomial Green17OrderedDirectionCount Green17TranslatedPolynomials

variable (n C : ℕ)

def initial {α : Type*} (z : α) (v : Fin n → α) (i : Fin C) :=
  if h : i.val<n then v ⟨i.val,h⟩ else z

noncomputable def resize (q : MvPolynomial (Fin C) (ZMod 3)) : MvPolynomial (Fin n) (ZMod 3) :=
  aeval (initial n C 0 (fun i : Fin n => X i)) q

theorem degree_le (q : MvPolynomial (Fin C) (ZMod 3)) : (resize n C q).totalDegree ≤ q.totalDegree := by
  apply substitution_degree
  intro i
  by_cases h : i.val<n <;> simp [initial,h]

theorem evaluation (q : MvPolynomial (Fin C) (ZMod 3)) (v : Fin n → ZMod 3) :
    eval v (resize n C q)=eval (initial n C 0 v) q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [resize]
  | add f g hf hg =>
    change eval v (aeval _ (f+g))=_
    rw [map_add,map_add,map_add]; exact congrArg₂ (·+·) hf hg
  | mul_X f i hf =>
    change eval v (aeval _ (f*X i))=_
    rw [map_mul,map_mul,map_mul,aeval_X,eval_X]
    apply congrArg₂ (·*·) hf
    by_cases h : i.val<n <;> simp [initial,h]

theorem at_zero (q : MvPolynomial (Fin C) (ZMod 3)) : eval 0 (resize n C q)=eval 0 q := by
  rw [evaluation]
  have e : initial n C (0 : ZMod 3) 0=0 := by funext i; simp [initial]
  rw [e]

theorem dir_prefix (b : Fin n → Bool) : dir (initial n C false b) = initial n C 0 (dir b) := by
  funext i
  by_cases h : i.val<n <;> simp [initial,h,dir]

theorem neg_prefix (v : Fin n → ZMod 3) : initial n C 0 (-v) = -initial n C 0 v := by
  funext i
  by_cases h : i.val<n <;> simp [initial,h]

theorem tail_bound (S : Finset (Fin n → Bool)) (h : ∀ b ∈ S, initial n C false b=fun _ => false) :
    S.card ≤ 2^(n-C) := by
  classical
  let idx (i : Fin (n-C)) : Fin n := ⟨C+i.val,by have := i.isLt; omega⟩
  let f (b : Fin n → Bool) (i : Fin (n-C)) := b (idx i)
  have maps : Set.MapsTo f S (univ : Finset (Fin (n-C) → Bool)) := fun _ _ => mem_univ _
  have inj : Set.InjOn f S := by
    intro b hb b' hb' eq
    funext i
    by_cases hi : i.val<C
    · let j : Fin C := ⟨i.val,hi⟩
      have l := congrFun (h b hb) j
      have r := congrFun (h b' hb') j
      simpa [initial,j,i.isLt] using l.trans r.symm
    · let j : Fin (n-C) := ⟨i.val-C,by have := i.isLt; omega⟩
      have he : idx j=i := Fin.ext (by dsimp [idx,j]; omega)
      simpa [f,he] using congrFun eq j
  simpa using card_le_card_of_injOn f maps inj

end Green17PolynomialPrefixMap

#print axioms Green17PolynomialPrefixMap.initial
#print axioms Green17PolynomialPrefixMap.resize
#print axioms Green17PolynomialPrefixMap.degree_le
#print axioms Green17PolynomialPrefixMap.evaluation
#print axioms Green17PolynomialPrefixMap.at_zero
#print axioms Green17PolynomialPrefixMap.dir_prefix
#print axioms Green17PolynomialPrefixMap.neg_prefix
#print axioms Green17PolynomialPrefixMap.tail_bound
