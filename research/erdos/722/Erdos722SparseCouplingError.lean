import Erdos722SparseExposureBounds
import Erdos722CriticalCouplingTotals

/-! The size-biased error for a partial design and a point-sparse uniform target. -/
namespace Erdos722.SparseTarget
open Finset Equiv GlobalOverlap PoissonOverlap
noncomputable section

theorem sparse_coupling_raw {v k P Q U R : ℕ} {D T : Finset (Finset (Fin v))}
    (uniform : ∀ A∈D,A.card=k) (target : ∀ B∈T,B.card=k) (fit : 1≤k)
    (dload : ∀ x,pointLoad D x≤P) (tload : ∀ x,pointLoad T x≤Q)
    (allBound : ∀ A∈D,∀ B∈T,(∑ h∈imageFibre A B,((winners D T h).erase B).card) ≤ U*(imageFibre A B).card)
    (touchBound : ∀ A∈D,∀ B∈T,v*(∑ h∈imageFibre A B,(touching B ((winners D T h).erase B)).card)
      ≤ R*(imageFibre A B).card) :
    (v:ℝ)*couplingError D T ≤
      ((v*k*(T.card*P+D.card*Q)*(∑ g : Perm (Fin v),common D T g) +
        (k^2*U+R)*D.card*T.card*Fintype.card (Perm (Fin v)) : ℕ):ℝ) := by
  let G := Fintype.card (Perm (Fin v))
  let c := k^2*U+R
  let O (A B : Finset (Fin v)) (g : Perm (Fin v)) := (touching (A.map g.toEmbedding∪B) (winners D T g)).card
  let N (A B : Finset (Fin v)) (g : Perm (Fin v)) :=
    ((touching (A.map g.toEmbedding∪B) (winners D T (forceBlock A B g))).erase B).card
  let u := ∑ A∈D,∑ B∈T,∑ g : Perm (Fin v), O A B g
  let w := ∑ A∈D,∑ B∈T,∑ g : Perm (Fin v), N A B g
  have old : u≤k*(T.card*P+D.card*Q)*∑ g : Perm (Fin v),common D T g := by
    dsimp only [u]
    simp_rw [sum_comm (s:=T) (t:=univ)]
    rw [sum_comm]
    calc
      _ ≤ ∑ g : Perm (Fin v),common D T g*k*(T.card*P+D.card*Q) :=
        sum_le_sum fun g _ => sparse_old_exposure target dload tload g
      _ = _ := by simp_rw [←sum_mul];ring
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
        exact sparse_new_exposure uniform target ha hb fit (allBound A ha B hb) (touchBound A ha B hb)
      _ = _ := by simp;ring
  have ab : couplingError D T≤((u+w:ℕ):ℝ) := by
    dsimp only [couplingError,u,w]
    push_cast
    simp_rw [←sum_add_distrib]
    apply sum_le_sum
    intro A ha
    apply sum_le_sum
    intro B hb
    have pos : B.Nonempty := card_pos.mp (by rw [target B hb];omega)
    exact sum_le_sum fun g _ => exposed_error D T ha hb ((uniform A ha).trans (target B hb).symm) pos g
  have bound := Nat.add_le_add (Nat.mul_le_mul_left v old) new
  rw [←mul_add] at bound
  have natBound : v*(u+w) ≤ v*k*(T.card*P+D.card*Q)*(∑ g : Perm (Fin v),common D T g)+c*D.card*T.card*G := by
    simpa only [mul_assoc] using bound
  exact (mul_le_mul_of_nonneg_left ab (Nat.cast_nonneg v)).trans (by exact_mod_cast natBound)

#print axioms sparse_coupling_raw
end
end Erdos722.SparseTarget
