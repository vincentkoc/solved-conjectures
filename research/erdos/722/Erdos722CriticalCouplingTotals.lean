import Erdos722NewCommonBlockExposure
import Erdos722OldCommonBlockExposure

/-! The unnormalized error of the size-biased overlap coupling for two fixed critical-rank designs. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv GlobalOverlap
noncomputable section

def couplingError {v : ℕ} (D T : Finset (Finset (Fin v))) :=
  ∑ A∈D,∑ B∈T,∑ g : Perm (Fin v),|(common D T g:ℝ)+1-common D T (forceBlock A B g)|

theorem critical_coupling_error {v t : ℕ} {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t (2*t)) (e : T.IsBlockDesign t (2*t)) (ht : 0<t) (large : 4*(2*t)≤v) :
    (v:ℝ)*couplingError D T ≤
      ((2*(2*t)^2*D.card*T.card*(∑ g : Perm (Fin v),common D T g) +
        ((2*t)^2*tailConstant t 0+tailConstant t 1)*D.card*T.card*Fintype.card (Perm (Fin v)) : ℕ):ℝ) := by
  let k := 2*t
  let G := Fintype.card (Perm (Fin v))
  let c := k^2*tailConstant t 0+tailConstant t 1
  let U (A B : Finset (Fin v)) (g : Perm (Fin v)) := (touching (A.map g.toEmbedding∪B) (winners D T g)).card
  let V (A B : Finset (Fin v)) (g : Perm (Fin v)) :=
    ((touching (A.map g.toEmbedding∪B) (winners D T (forceBlock A B g))).erase B).card
  let u := ∑ A∈D,∑ B∈T,∑ g : Perm (Fin v), U A B g
  let w := ∑ A∈D,∑ B∈T,∑ g : Perm (Fin v), V A B g
  have old : v*u≤2*k^2*D.card*T.card*∑ g : Perm (Fin v),common D T g := by
    dsimp only [u]
    simp_rw [sum_comm (s:=T) (t:=univ)]
    rw [sum_comm,mul_sum]
    calc
      _ ≤ ∑ g : Perm (Fin v),2*common D T g*k^2*D.card*T.card :=
        sum_le_sum fun g _ => old_exposure_bound d e ht (by omega) g
      _ = _ := by simp_rw [←sum_mul,←mul_sum];ring
  have new : v*w≤c*D.card*T.card*G := by
    dsimp only [w]
    simp_rw [mul_sum]
    calc
      _ ≤ ∑ _A∈D,∑ _B∈T,c*G := by
        apply sum_le_sum
        intro A ha
        apply sum_le_sum
        intro B hb
        rw [←mul_sum]
        exact new_exposure_bound d e ha hb ht large
      _ = _ := by simp;ring
  have ab : couplingError D T≤((u+w:ℕ):ℝ) := by
    dsimp only [couplingError,u,w]
    push_cast
    simp_rw [←sum_add_distrib]
    apply sum_le_sum
    intro A ha
    apply sum_le_sum
    intro B hb
    have pos : B.Nonempty := card_pos.mp (by rw [e.1 B hb];omega)
    exact sum_le_sum fun g _ => exposed_error D T ha hb ((d.1 A ha).trans (e.1 B hb).symm) pos g
  have bound := Nat.add_le_add old new
  rw [←mul_add] at bound
  exact (mul_le_mul_of_nonneg_left ab (Nat.cast_nonneg v)).trans (by exact_mod_cast bound)

#print axioms couplingError
#print axioms critical_coupling_error
end
end Erdos722.PoissonOverlap
