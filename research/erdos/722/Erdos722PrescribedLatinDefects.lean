import Erdos722PlaneDefectAlternative

/-! # Constructing four-point Latin cubes from prescribed defects -/
namespace Erdos722.PlaneSpectrum
open FourPoint IndexTwoMotions LatinFillings PathTransport
open scoped Classical
noncomputable section

def AxisFree (F : Word → Fibre) : Prop :=
  ∀ (x : Word) (j : Fin 3) (v : Fibre),F (x+Pi.single j v)=F x → v=0

private def triple (a b c : Symbol) : Word := ![symbols.symm a,symbols.symm b,symbols.symm c]

private theorem recover_coordinate {F : Word → Fibre} (free : AxisFree F) (j : Fin 3)
    {x y : Word} (same : ∀ i≠j,x i=y i) (eq : F x=F y) : x j=y j := by
  have step : y+Pi.single j (x j-y j)=x := by
    funext i
    by_cases h : i=j
    · subst i;simp
    · simp [Pi.single,Function.update_of_ne h,same i h]
  exact sub_eq_zero.mp (free y j _ (by rwa [step]))

theorem realize_value (F : Word → Fibre) (free : AxisFree F) :
    ∃ q : Quasigroup,∀ x,value q x=F x := by
  let T : Table := fun a b c => symbols (F (triple a b c))
  have latin : Latin T := by
    refine ⟨?_,?_,?_⟩
    · intro b c a a' eq
      apply symbols.symm.injective
      apply recover_coordinate free (0:Fin 3) (x:=triple a b c) (y:=triple a' b c) _ (symbols.injective eq)
      intro i ne
      fin_cases i <;> simp_all [triple]
    · intro a c b b' eq
      apply symbols.symm.injective
      apply recover_coordinate free (1:Fin 3) (x:=triple a b c) (y:=triple a b' c) _ (symbols.injective eq)
      intro i ne
      fin_cases i <;> simp_all [triple]
    · intro a b c c' eq
      apply symbols.symm.injective
      apply recover_coordinate free (2:Fin 3) (x:=triple a b c) (y:=triple a b c') _ (symbols.injective eq)
      intro i ne
      fin_cases i <;> simp_all [triple]
  refine ⟨⟨T,latin⟩,fun x => ?_⟩
  change symbols.symm (symbols (F (triple (symbols (x 0)) (symbols (x 1)) (symbols (x 2)))))=F x
  rw [Equiv.symm_apply_apply]
  apply congrArg F
  funext j
  fin_cases j <;> simp [triple]

theorem realize_defect (D : Word → Fibre)
    (free : ∀ (x : Word) (j : Fin 3) (v : Fibre), D (x+Pi.single j v)=D x+v → v=0) :
    ∃ q : Quasigroup,∀ x,defect q x=D x := by
  have shifts : AxisFree (fun x => D x+total x) := by
    intro x j v eq
    have add : total (x+Pi.single j v)=total x+v := (totalHom.map_add ..).trans (congrArg (total x+·) (total_single j v))
    dsimp only at eq
    rw [add,add_comm (total x),←add_assoc,add_right_cancel_iff] at eq
    exact free x j v (by rw [←eq,add_assoc,fibre_double,add_zero])
  obtain ⟨q,h⟩ := realize_value _ shifts
  exact ⟨q,fun x => by simp only [defect,h,add_assoc,fibre_double,add_zero]⟩

#print axioms realize_value
#print axioms realize_defect
end
end Erdos722.PlaneSpectrum
