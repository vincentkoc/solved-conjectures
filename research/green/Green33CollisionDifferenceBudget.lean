import Green33AbelianSixthDeficit
import Green33AutomorphismEnergyBounds
import Green33EvenOrderDoublingCosets
import Green33DilationSliceBounds

/-! A reflected full basis has a sparse noncentral difference surplus.
The squared multiplicities of doubled labels cost only the differences
in the two-torsion subgroup. -/
namespace Green33QuadraticDeficit
open Finset Green33ReflectionRigidity Green33Multiplicity Green33DilatedProfile Green33CoreSpectrum
open Green33TailEnergy Green33TorsionDeficit Green33EvenOrderDefect Green33FifthDeficit
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def surplus (D:Finset G) (c t:G):ℝ:=|signedError D c (c+t)|

theorem surplus_budget (D:Finset G) (c:G) (st:reflectedPart D c=D) (full:D+D=univ)
    (H:ℕ) (bd:D.card^2≤2*Fintype.card G+H):
    (∑ t:G,surplus D c t)≤(H:ℝ)+4 ∧
    ∀ t:G,(diffReps D t:ℝ)≤2+surplus D c t+(if t=0 then (D.card:ℝ) else 0) :=by
  have v:=error_norm D c st
  have b:(D.card:ℝ)^2≤2*(Fintype.card G:ℝ)+H:=by exact_mod_cast bd
  simp [full] at v
  constructor
  · rw [show (∑ t:G,surplus D c t)=∑ t:G,|signedError D c t| from
      Fintype.sum_equiv (Equiv.addLeft c) _ _ (fun _=>rfl)]
    linarith only [v,b]
  · intro t
    have h:=le_abs_self (signedError D c (c+t))
    unfold surplus
    rw [shifted_diff D c st]
    dsimp only [signedError] at h
    by_cases nz:t=0 <;> simp [signedError,nz] at h ⊢ <;>
      linarith only [h,Nat.cast_nonneg (α:=ℝ) (diagonalReps D (c+t)),Nat.cast_nonneg (α:=ℝ) (diagonalReps D c)]

theorem double_weight_energy (D:Finset G):
    (∑ z:G,(diagonalReps D z)^2)=∑ t∈twoTorsion G,diffReps D t:=by
  let φ:=doubling G
  have ident (z:G):labeled ({0}:Finset G) D φ z=diagonalReps D z:=by
    simp only [labeled,diagonalReps,card_filter,sum_product,sum_singleton,zero_add,φ,doubling,AddMonoidHom.add_apply,AddMonoidHom.id_apply]
  have single (t:G):diffReps ({0}:Finset G) t=if t=0 then 1 else 0:=by
    simp only [diffReps,card_filter,sum_product,sum_singleton,sub_self];by_cases eq:t=0 <;> simp [eq,eq_comm]
  have e:=labeled_energy ({0}:Finset G) D φ
  simp only [ident,single,mul_ite,mul_one,mul_zero] at e
  simpa only [twoTorsion,φ,doubling,AddMonoidHom.add_apply,AddMonoidHom.id_apply,sum_filter] using e

theorem weights_bound (D:Finset G) (c:G) (st:reflectedPart D c=D) (full:D+D=univ)
    (H:ℕ) (bd:D.card^2≤2*Fintype.card G+H):
    (∑ z:G,(diagonalReps D z:ℝ)^2)≤D.card+2*((twoTorsion G).card:ℝ)+H+4:=by
  obtain ⟨mass,roof⟩:=surplus_budget D c st full H bd
  have sq:(∑ z:G,(diagonalReps D z:ℝ)^2)=∑ t∈twoTorsion G,(diffReps D t:ℝ):=by exact_mod_cast double_weight_energy D
  have h:=sum_le_sum (s:=twoTorsion G) (fun t _=>roof t)
  have sub: (∑ t∈twoTorsion G,surplus D c t)≤∑ t:G,surplus D c t:=
    sum_le_univ_sum_of_nonneg (fun t=>abs_nonneg _)
  have contains:(0:G)∈twoTorsion G:=by simp [twoTorsion]
  rw [sq]
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',contains,if_true] at h
  linarith only [h,sub,mass]

#print axioms surplus_budget
#print axioms double_weight_energy
#print axioms weights_bound
end Green33QuadraticDeficit
