import Green17NormPairPolynomial
import Green17PairedCoordinateDirections

/-! # A single polynomial fibre attaining the local degree cost -/

namespace Green17SharpDegreeCost

open Finset MvPolynomial Green17OrderedDirectionCount Green17PolynomialColourDirections
open Green17PairedCoordinateFibre Green17PairedCoordinateDirections

variable (k t : ℕ)

noncomputable def level {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 3)) : Finset (Fin n → ZMod 3) :=
  univ.filter fun x => eval x p=0

noncomputable def polynomial (hk : k ≠ 0) :=
  Green17NormPairPolynomial.mix k hk
    (fun j : Fin (k+1) => form (k+1+k) t (j.castAdd k))
    (fun j : Fin k => form (k+1+k) t (Fin.natAdd (k+1) j))

theorem polynomial_degree (hk : k ≠ 0) : (polynomial k t hk).totalDegree ≤ k+1 :=
  Green17NormPairPolynomial.degree_bound hk _ _ (fun _ => degree_form ..) (fun _ => degree_form ..)

theorem zeros (hk : k ≠ 0) (v : Fin ((k+1+k)+(k+1+k)+t) → ZMod 3) :
    eval v (polynomial k t hk)=0 ∧ eval (-v) (polynomial k t hk)=0 ↔
      ∀ i, eval v (form (k+1+k) t i)=0 := by
  unfold polynomial
  rw [Green17NormPairPolynomial.simultaneous hk _ _ v
    (fun i => by simp [form,add_comm]) (fun i => by simp [form,add_comm])]
  exact ⟨fun ⟨l,r⟩ => Fin.addCases l r,fun h => ⟨fun _ => h _,fun _ => h _⟩⟩

theorem origin (hk : k ≠ 0) : eval 0 (polynomial k t hk)=0 :=
  ((zeros k t hk 0).mpr (fun i => by simp [form])).1

theorem allowed (hk : k ≠ 0) : good (level (polynomial k t hk)) 0 = freeBits (k+1+k) t := by
  ext b
  simp only [good,level,freeBits,mem_filter,mem_univ,true_and,zero_add,twice,zeros]
  exact forall_congr' (fun i => pair_zero (k+1+k) t b i)

/-- The degree is k+1. Exactly 4k+2 coordinates are forced at the origin. -/
theorem witness : ∃ p : MvPolynomial (Fin ((k+1+k)+(k+1+k)+t)) (ZMod 3),
    p.totalDegree ≤ k+1 ∧ eval 0 p=0 ∧ (good (level p) 0).card=2^t := by
  by_cases h : k=0
  · subst k
    refine ⟨form 1 t 0,degree_form ..,by simp [form],?_⟩
    have eq : level (form 1 t 0)=fibre 1 t := by
      ext x
      simp only [level,mem_filter,mem_univ,true_and,mem_fibre]
      exact ⟨fun hx i => Subsingleton.elim i 0 ▸ hx,fun hx => hx 0⟩
    have mem : (0 : Fin (1+1+t) → ZMod 3) ∈ fibre 1 t := by simp [fibre]
    rw [eq,translated 1 t mem,free_size]
  · exact ⟨polynomial k t h,polynomial_degree k t h,origin k t h,by rw [allowed,free_size]⟩

end Green17SharpDegreeCost

#print axioms Green17SharpDegreeCost.level
#print axioms Green17SharpDegreeCost.polynomial
#print axioms Green17SharpDegreeCost.polynomial_degree
#print axioms Green17SharpDegreeCost.zeros
#print axioms Green17SharpDegreeCost.origin
#print axioms Green17SharpDegreeCost.allowed
#print axioms Green17SharpDegreeCost.witness
