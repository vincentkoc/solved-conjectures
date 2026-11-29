import Green53SelectorPolar

/-! # One missing value can require quadratically many independent linear forms -/

open scoped Pointwise

open Green53PolynomialColours Green53CommonShiftSpace
open scoped Classical
namespace Green53QuadraticProfiles

local notation "F" => ZMod 2
abbrev Binary (d : ℕ) := Fin d → F

def initial_example : OneMissing (Binary 0) (Binary 1) where
  value := fun _ => 0
  polar := 0
  quadratic := by simp
  missing := 1
  image v := by
    constructor
    · rintro ⟨_,rfl⟩ h
      exact (by decide : (0:F)≠1) (congrFun h 0)
    · intro ne
      refine ⟨0,?_⟩
      funext i
      rcases (show ∀ a : F, a=0 ∨ a=1 from by decide) (v i) with h|h
      · exact h.symm
      · exact (ne (funext (fun j => by rw [Subsingleton.elim j i];exact h))).elim
  no_period := fun a _ => Subsingleton.elim a 0

theorem missing_examples (k : ℕ) : ∃ n, 2*n+2=(k+1)*(k+2) ∧
    Nonempty (OneMissing (Binary n) (Binary (k+1))) := by
  induction k with
  | zero => exact ⟨0,rfl,⟨initial_example⟩⟩
  | succ k ih =>
    obtain ⟨n,dim,⟨E⟩⟩ := ih
    let U := F × (Binary (k+1) × Binary n)
    let V := F × Binary (k+1)
    let m := 1+(k+1)+n
    let e : U ≃ₗ[F] Binary m := (Module.finBasisOfFinrankEq F U (n:=m) (by
      simp [U,Binary,m,Module.finrank_prod,Nat.add_assoc])).equivFun
    let j : V ≃ₗ[F] Binary (k+1+1) := (Module.finBasisOfFinrankEq F V (n:=k+1+1) (by
      simp [V,Binary,Module.finrank_prod,Nat.add_comm])).equivFun
    refine ⟨m,?_,⟨reindex (extend_example E) e j⟩⟩
    dsimp only [m]
    nlinarith

theorem missing_value_lower (d : ℕ) (hd : 0<d) :
    ∃ (n : ℕ) (f : Binary n → Binary d) (v : Binary d), 2*n+2=d*(d+1) ∧
      (∀ i, Degree 2 (fun x => f x i)) ∧ Set.range f={y | y≠v} ∧
      ∀ (m : ℕ) (L : Binary n →ₗ[F] Binary m) (g : Binary m → Binary d),
        f=g ∘ L → n ≤ m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  obtain ⟨n,size,⟨E⟩⟩ := missing_examples k
  refine ⟨n,E.value,E.missing,size,quadratic_coordinates E.value E.polar E.quadratic,?_,?_⟩
  · exact Set.ext E.image
  · intro m L g eq'
    simpa [Binary] using factor_dimension E L g eq'

end Green53QuadraticProfiles

#print axioms Green53QuadraticProfiles.initial_example
#print axioms Green53QuadraticProfiles.missing_examples
#print axioms Green53QuadraticProfiles.missing_value_lower
