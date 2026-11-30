import Green17PointwisePolynomialCertificates

/-! # A ternary fibre with one pair of constrained coordinates per equation -/

namespace Green17PairedCoordinateFibre

open Finset MvPolynomial

variable (r t : ℕ)

def left (i : Fin r) : Fin (r+r+t) := (i.castAdd r).castAdd t

def right (i : Fin r) : Fin (r+r+t) := (Fin.natAdd r i).castAdd t

def tail (i : Fin t) : Fin (r+r+t) := Fin.natAdd (r+r) i

def fibre : Finset (Fin (r+r+t) → ZMod 3) :=
  univ.filter fun x => ∀ j, x (left r t j)+x (right r t j)=0

noncomputable def form (j : Fin r) : MvPolynomial (Fin (r+r+t)) (ZMod 3) :=
  X (left r t j)+X (right r t j)

theorem degree_form (j : Fin r) : (form r t j).totalDegree ≤ 1 :=
  (totalDegree_add ..).trans (by simp)

theorem mem_fibre (x : Fin (r+r+t) → ZMod 3) :
    x ∈ fibre r t ↔ ∀ i, eval x (form r t i)=0 := by
  simp [fibre,form]

def pack {α : Type*} (v w : Fin r → α) (z : Fin t → α) : Fin (r+r+t) → α :=
  Fin.append (Fin.append v w) z

theorem recover {α : Type*} (x : Fin (r+r+t) → α) :
    pack r t (fun i => x (left r t i)) (fun i => x (right r t i)) (fun i => x (tail r t i))=x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp only [pack,left,right,tail,Fin.append_left,Fin.append_right]
  · simp [pack,tail]

theorem fibre_size : (fibre r t).card=3^(r+t) := by
  classical
  let U : Finset ((Fin r → ZMod 3) × (Fin t → ZMod 3)) := univ
  have h : (fibre r t).card=U.card := by
    apply card_nbij' (fun x => (fun i => x (left r t i),fun i => x (tail r t i)))
      (fun w => pack r t w.1 (-w.1) w.2)
    · exact fun _ _ => mem_univ _
    · intro w _
      apply mem_filter.mpr
      refine ⟨mem_univ _,fun i => ?_⟩
      simp only [pack,left,right,Fin.append_left,Fin.append_right,Pi.neg_apply,add_neg_cancel]
    · intro x hx
      have hright : -(fun i => x (left r t i)) = fun i => x (right r t i) := by
        funext i
        have h := (mem_filter.mp hx).2 i
        change -x (left r t i) = x (right r t i)
        exact (neg_eq_of_add_eq_zero_right h)
      change pack r t _ _ _=x
      rw [hright]
      exact recover r t x
    · intro w _
      apply Prod.ext <;> funext i <;> simp [pack,left,tail]
  simpa [U,pow_add] using h

end Green17PairedCoordinateFibre

#print axioms Green17PairedCoordinateFibre.left
#print axioms Green17PairedCoordinateFibre.right
#print axioms Green17PairedCoordinateFibre.tail
#print axioms Green17PairedCoordinateFibre.fibre
#print axioms Green17PairedCoordinateFibre.form
#print axioms Green17PairedCoordinateFibre.degree_form
#print axioms Green17PairedCoordinateFibre.mem_fibre
#print axioms Green17PairedCoordinateFibre.pack
#print axioms Green17PairedCoordinateFibre.recover
#print axioms Green17PairedCoordinateFibre.fibre_size
