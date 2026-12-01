import Green51SelectableSparseSlopes
import Green51MaskedSeedPruning

/-! # Selecting seed directions with bounded fibre sizes -/

open scoped Pointwise

open Finset Green51LineProjection Green51MaskLift
open scoped Classical Pointwise

namespace Green51SharedLines

variable {H K I : Type*} [AddCommGroup H] [DecidableEq H] [Field K] [DecidableEq K]
    [Fintype K] [Fintype I]

theorem fibre_size {n h : ℕ} (hp : 0 < h) (bound : n*n-n ≤ h*h) : n ≤ h := by
  by_contra! hn
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show h+1 ≤ n from hn)
  subst n
  have eq : (h+1+u)*(h+1+u)-(h+1+u) = (h+1+u)*(h+u) := by
    rw [show h+1+u=(h+u)+1 by omega, Nat.mul_add, mul_one]
    omega
  rw [eq] at bound
  have lower := Nat.mul_le_mul (show h+1 ≤ h+1+u by omega) (show h ≤ h+u by omega)
  rw [Nat.add_mul,one_mul] at lower
  omega

theorem sparse_slopes {D : Finset (H × (K × K))} (zero : 0 ∉ D) (h l : ℕ) (hp : 0 < h)
    (space : D.card+l+Fintype.card I ≤ Fintype.card K)
    (mass : D.card*D.card ≤ l*(h*h+1)) :
    ∃ s : I ↪ K,∀ i, (∀ x : K,(0,(x,s i*x)) ∉ D) ∧
      ∀ v : H × K,(D.filter fun z => project (s i) z=v).card ≤ h := by
  have tally := (heavy_budget D (h*h)).trans ((Nat.sub_le ..).trans mass)
  have low : (heavy D (h*h)).card ≤ l := by
    by_contra! excess
    exact (not_lt_of_ge tally) (Nat.mul_lt_mul_of_pos_right excess (by omega))
  obtain ⟨s,clear⟩ := select (I := I) zero (h*h) (by omega)
  exact ⟨s,fun i => ⟨(clear i).1,fun v => fibre_size hp ((clear i).2 v)⟩⟩

theorem protect_seed [Fintype H] {D : Finset (H × (K × K))} (two : ∀ u : H,u+u=0)
    (lab : I → H) (s : I ↪ K) (clear : ∀ i x,(0,(x,s i*x)) ∉ D) :
    Disjoint ((system lab s \ badEnds lab s D)+(system lab s \ badEnds lab s D)) D := by
  classical
  apply prune_safe
  intro i x y
  have row : point lab s i x+point lab s i y=(0,(x+y,s i*(x+y))) :=
    Prod.ext (two _) (Prod.ext rfl (mul_add ..).symm)
  rw [row];exact clear i (x+y)

end Green51SharedLines

#print axioms Green51SharedLines.fibre_size
#print axioms Green51SharedLines.sparse_slopes
#print axioms Green51SharedLines.protect_seed
