import Green51BinaryDualPivots
import Green51UniformLinearImageTests

/-! # Single and paired Hamming ball tests for binary linear forms -/

open scoped Pointwise

open Green51LabelledOmissions
open Finset Green51FibreBalance Green51SparseOrbitCounts Green51LabelledCoverPaths Green51BalancedOmissions
open scoped Classical

namespace Green51ShearErasureCodes

noncomputable def ball {t : ℕ} (y : Fin t → F) (d : ℕ) : Prop :=
  (univ.filter fun j => y j≠0).card≤d

noncomputable def mass (t d : ℕ) : ℝ := event_mean (fun y : Fin t → F => ball y d)

theorem independent_events {X Y : Type*} [Fintype X] [Fintype Y] (P : X → Prop) (Q : Y → Prop) :
    event_mean (fun p : X×Y => P p.1 ∧ Q p.2)=event_mean P*event_mean Q := by
  classical
  let iP (x : X) : ℝ := if P x then 1 else 0
  let iQ (y : Y) : ℝ := if Q y then 1 else 0
  have inner (x : X) : finite_mean (fun y => iP x*iQ y)=iP x*finite_mean iQ := by
    by_cases h : P x
    · simp [iP,h]
    · simp [iP,h,finite_mean]
  calc
    _ = finite_mean (fun p : X×Y => iP p.1*iQ p.2) := by
      apply congrArg finite_mean
      funext p
      by_cases h : P p.1 <;> by_cases j : Q p.2 <;> simp [h,j,iP,iQ]
    _ = finite_mean (fun x => finite_mean (fun y => iP x*iQ y)) := product_mean (fun (x : X) (y : Y) => iP x*iQ y)
    _ = _ := by
      simp_rw [inner]
      rw [show (fun x => iP x*finite_mean iQ)=(fun x => finite_mean iQ*iP x) from funext (fun x => mul_comm _ _),finite_mean_mul,mul_comm]
      rfl

variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]

theorem word_mass {φ : Module.Dual F V} (non : φ≠0) (t d : ℕ) :
    event_mean (fun B : Fin t → V => (support B φ).card≤d)=mass t d :=
  uniform_rows φ (LinearMap.surjective non) t (fun y => ball y d)

theorem pair_word_mass {φ ψ : Module.Dual F V} (hp : φ≠0) (hq : ψ≠0) (ne : φ≠ψ) (t d : ℕ) :
    event_mean (fun B : Fin t → V => (support B φ).card≤d ∧ (support B ψ).card≤d)=(mass t d)^2 := by
  let split := Equiv.arrowProdEquivProdArrow (Fin t) (fun _ => F) (fun _ => F)
  let test := fun p : (Fin t → F)×(Fin t → F) => ball p.1 d ∧ ball p.2 d
  have first := uniform_rows (φ.prod ψ) (pair_onto hp hq ne) t (fun x => test (split x))
  have second := event_equivalence split test
  calc
    _ = event_mean (fun x => test (split x)) := first
    _ = event_mean test := second
    _ = _ := (independent_events (fun y : Fin t → F => ball y d) (fun y => ball y d)).trans
      (by simp only [mass,pow_two])

end Green51ShearErasureCodes

#print axioms Green51ShearErasureCodes.ball
#print axioms Green51ShearErasureCodes.mass
#print axioms Green51ShearErasureCodes.independent_events
#print axioms Green51ShearErasureCodes.word_mass
#print axioms Green51ShearErasureCodes.pair_word_mass
