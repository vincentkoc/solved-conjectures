import FormalConjectures.Wikipedia.MagicSquares
import SemimagicCubeProgressionGrid

/-! Obstructions on the original matrix of positive natural cubes with equal row and column sums. -/

set_option pp.fullNames true

open Finset

namespace MagicSquares.CubeSpacing

/-- For the original natural matrix, a primitive progression containing all its cube roots
has index width at least C times its step and squared width greater than 4 C times its start. -/
theorem original_progression (m : Fin 3 → Fin 3 → ℕ) (t : ℕ) (inj : m.Injective2)
    (rows : ∀ i, ∑ j, m i j = t) (cols : ∀ j, ∑ i, m i j = t)
    (a d K : ℕ) (ha : 0 < a) (hd : 0 < d) (cop : a.Coprime d)
    (roots : ∀ i j, ∃ z : ℕ, z ≤ K ∧ m i j = (a+d*z)^3) :
    let C : ℕ := if 3 ∣ d then 2 else 6
    C*d ≤ K ∧ 4*C*a < K^2 := by
  classical
  choose z hz hm using roots
  let x (i j : Fin 3) : ℤ := a+(d:ℤ)*(z i j:ℤ)
  have hcast (i j) : (m i j:ℤ)=(x i j)^3 := by
    dsimp [x]
    exact_mod_cast hm i j
  have xi : x.Injective2 := by
    intro i k j l eqn
    apply inj
    exact_mod_cast (show (m i j:ℤ)=(m k l:ℤ) by rw [hcast,hcast,eqn])
  have rs (i) : ∑ j, (x i j)^3 = (t:ℤ) := by
    simp_rw [← hcast]
    exact_mod_cast rows i
  have cs (j) : ∑ i, (x i j)^3 = (t:ℤ) := by
    simp_rw [← hcast]
    exact_mod_cast cols j
  have h := progression_grid (a:ℤ) (d:ℤ) (K:ℤ) (t:ℤ) (by exact_mod_cast ha)
    (by exact_mod_cast hd) cop.isCoprime (fun i j => (z i j:ℤ))
    (fun i j => ⟨Int.natCast_nonneg _,by exact_mod_cast hz i j⟩) xi rs cs
  by_cases g : 3 ∣ d
  · have gg : (3:ℤ) ∣ (d:ℤ) := by exact_mod_cast g
    simp only [if_pos g,if_pos gg] at h ⊢
    exact_mod_cast h
  · have gg : ¬ (3:ℤ) ∣ (d:ℤ) := by exact_mod_cast g
    simp only [if_neg g,if_neg gg] at h ⊢
    exact_mod_cast h

/-- Every witness to the pinned semimagic-cubes question has actual minimum and maximum
roots R and R+H satisfying 24R < H². -/
theorem original_diameter (m : Fin 3 → Fin 3 → ℕ) (t : ℕ) (inj : m.Injective2)
    (cubes : ∀ i j, ∃ n : ℕ, 0<n ∧ m i j=n^3)
    (rows : ∀ i, ∑ j, m i j = t) (cols : ∀ j, ∑ i, m i j = t) :
    ∃ R H : ℕ, (∃ i j, m i j=R^3) ∧ (∃ i j, m i j=(R+H)^3) ∧
      (∀ i j, R^3 ≤ m i j ∧ m i j ≤ (R+H)^3) ∧ 24*R < H^2 := by
  classical
  choose x pos eqn using cubes
  let f (p : Fin 3 × Fin 3) := x p.1 p.2
  obtain ⟨lo,_,least⟩ := exists_min_image univ f univ_nonempty
  obtain ⟨hi,_,most⟩ := exists_max_image univ f univ_nonempty
  have span (i j : Fin 3) : f lo ≤ x i j ∧ x i j ≤ f hi :=
    ⟨least (i,j) (mem_univ _),most (i,j) (mem_univ _)⟩
  have ordered : f lo ≤ f hi := (span hi.1 hi.2).1
  let H := f hi-f lo
  have endpt : f lo+H=f hi := Nat.add_sub_of_le ordered
  have root (i j) : ∃ z : ℕ, z ≤ H ∧ m i j=(f lo+1*z)^3 := by
    obtain ⟨h₀,h₁⟩ := span i j
    use x i j-f lo
    exact ⟨Nat.sub_le_sub_right h₁ _,by rw [one_mul,Nat.add_sub_of_le h₀,eqn]⟩
  have gap := original_progression m t inj rows cols (f lo) 1 H (pos lo.1 lo.2)
    (by decide) (by simp) root
  refine ⟨f lo,H,⟨lo.1,lo.2,eqn _ _⟩,⟨hi.1,hi.2,by rw [endpt]; exact eqn _ _⟩,?_,?_⟩
  · intro i j
    rw [endpt,eqn]
    obtain ⟨h₀,h₁⟩ := span i j
    exact ⟨Nat.pow_le_pow_left h₀ _,Nat.pow_le_pow_left h₁ _⟩
  · simpa only [show ¬ (3:ℕ) ∣ 1 by decide,if_false] using gap.2

end MagicSquares.CubeSpacing

#print axioms MagicSquares.CubeSpacing.original_progression
#print axioms MagicSquares.CubeSpacing.original_diameter
