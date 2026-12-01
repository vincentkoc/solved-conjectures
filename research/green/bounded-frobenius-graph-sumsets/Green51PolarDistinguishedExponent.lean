import Green51PolarExponentVectors

/-! # Uniqueness of the distinguished exponent in the polarized trace -/


open Finset Fintype

namespace Green51ReducedTrace

variable {s : ℕ}

theorem permutation_eq {b : Fin (s+1) → ℕ} (injective : Function.Injective b)
    {e g : Equiv.Perm (Fin (s+1))} {L : ℕ} (ze : b (e 0) = 0) (zg : b (g 0) = 0)
    (same : exponent b e L = exponent b g L) : e = g := by
  apply Equiv.ext
  intro i
  refine Fin.cases (injective (ze.trans zg.symm)) (fun j => ?_) i
  have eq := DFunLike.congr_fun same j
  simp only [exponent_apply,ze,zg,Nat.sub_zero] at eq
  exact injective (Nat.add_left_cancel (Nat.pow_right_injective (by decide : 2 ≤ 2) eq))

theorem distinguished {A : Type*} (b : A → Fin (s+1) → ℕ) (t : A)
    (g : Equiv.Perm (Fin (s+1))) (L : ℕ) (largest : ∀ a,weight (b a) ≤ weight (b t))
    (unique : ∀ a,weight (b a) = weight (b t) → a = t) (large : 1 < weight (b t))
    (zero : b t (g 0) = 0) (injective : Function.Injective (b t)) (a : A)
    (e : Equiv.Perm (Fin (s+1))) :
    exponent (b a) e L = exponent (b t) g L ↔ a = t ∧ e = g := by
  constructor
  · intro same
    obtain ⟨eq,ze⟩ := maximal_index (b a) (b t) e g L (largest a) large zero same
    obtain rfl := unique a eq
    exact ⟨rfl,permutation_eq injective ze zero same⟩
  · rintro ⟨rfl,rfl⟩
    rfl

end Green51ReducedTrace

#print axioms Green51ReducedTrace.permutation_eq
#print axioms Green51ReducedTrace.distinguished
