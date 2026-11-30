import Green16TrivialWeightedProfiles
import Mathlib

/-! # A finite obstruction for arbitrary digit boxes of a Zhao-free set -/

namespace Green16ZhaoDigitBoxBudget

open Finset Green16 Green16TrivialWeightedProfiles

theorem difference_unique {S : Finset ℕ} (free : ZhaoSolutionFree S) {a b c d : ℕ}
    (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S) (ne : a≠b) (eq : b+c=a+d) :
    a=c ∧ b=d := by
  have h := free a ha a ha d hd b hb b hb c hc (by omega)
  rcases (classification ..).mp h with same|swap
  · exact False.elim (ne same.1)
  · exact ⟨swap.2.1,swap.2.2.2⟩

abbrev Digits (n m : ℕ) := Fin n → Fin (m+1)

def fingerprint {n m : ℕ} (a b : Digits n m) : Fin n → Fin (2*m+1) :=
  fun i => ⟨(b i).val+m-(a i).val,by have := (b i).isLt; omega⟩

def neutral (n m : ℕ) : Fin n → Fin (2*m+1) := fun _ => ⟨m,by omega⟩

theorem coordinate {n m : ℕ} {a b c d : Digits n m} (e : fingerprint a b=fingerprint c d)
    (i : Fin n) : (b i).val+(c i).val=(a i).val+(d i).val := by
  have h := congrArg Fin.val (congrFun e i)
  change (b i).val+m-(a i).val=(d i).val+m-(c i).val at h
  have := (a i).isLt; have := (c i).isLt
  omega

theorem neutral_iff {n m : ℕ} {a b : Digits n m} : fingerprint a b=neutral n m ↔ a=b := by
  have self : fingerprint a a=neutral n m := by
    funext i; apply Fin.ext
    simp [fingerprint,neutral]
  constructor
  · intro e
    have h := coordinate (e.trans self.symm)
    funext i; apply Fin.ext
    have := h i
    omega
  · rintro rfl; exact self

theorem budget {n m : ℕ} (w : Fin n → ℕ) (offset : ℕ) (S : Finset ℕ)
    (box : ∀ s∈S,∃ x : Digits n m,s=offset+∑ i,w i*(x i).val) (free : ZhaoSolutionFree S) :
    S.card*(S.card-1)≤(2*m+1)^n-1 := by
  classical
  let digits (s : ℕ) : Digits n m := if h : s∈S then (box s h).choose else fun _ => 0
  have realizes {s : ℕ} (h : s∈S) : s=offset+∑ i,w i*(digits s i).val := by
    simpa only [digits,dif_pos h] using (box s h).choose_spec
  let f := fun p : ℕ × ℕ => fingerprint (digits p.1) (digits p.2)
  let T := (univ : Finset (Fin n → Fin (2*m+1))).erase (neutral n m)
  have maps : ∀ p∈S.offDiag,f p∈T := by
    intro p hp
    obtain ⟨a,b,ne⟩ := mem_offDiag.mp hp
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro e
    exact ne ((realizes a).trans ((congrArg (fun v : Digits n m => offset+∑ i,w i*(v i).val)
      (neutral_iff.mp e)).trans (realizes b).symm))
  have inj : Set.InjOn f (S.offDiag : Set (ℕ × ℕ)) := by
    intro p hp q hq e
    obtain ⟨a,b,ne⟩ := mem_offDiag.mp hp
    obtain ⟨c,d,_⟩ := mem_offDiag.mp hq
    have he : p.2+q.1=p.1+q.2 := by
      calc
        _ = 2*offset+∑ i,w i*((digits p.2 i).val+(digits q.1 i).val) := by
          simp only [mul_add,sum_add_distrib]; linarith only [realizes b,realizes c]
        _ = 2*offset+∑ i,w i*((digits p.1 i).val+(digits q.2 i).val) := by
          apply congrArg (2*offset+·)
          exact sum_congr rfl (fun i _ => congrArg (w i*·) (coordinate e i))
        _ = _ := by simp only [mul_add,sum_add_distrib]; linarith only [realizes a,realizes d]
    obtain ⟨l,r⟩ := difference_unique free a b c d ne he
    exact Prod.ext l r
  have card := card_le_card_of_injOn f maps inj
  simpa [T,Nat.mul_sub,Fintype.card_fun] using card

end Green16ZhaoDigitBoxBudget

#print axioms Green16ZhaoDigitBoxBudget.budget
