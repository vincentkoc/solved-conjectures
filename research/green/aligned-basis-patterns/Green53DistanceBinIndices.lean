import Green53SimultaneousDistanceBoxes
import Green53PairedDistanceCollisions

/-! # Quantized distances and close pairs in the central box -/

open scoped Pointwise

namespace Green53AlignedGaussianWindows
open Finset
open scoped Classical
variable {J : Type*} [Fintype J] {m : ℕ}

noncomputable def distanceCode (c : Fin m → J → F) (T w : ℕ) (x : J → F)
    (i : Fin m) : Fin (2*T/w+1) :=
  ⟨min (2*T/w) ((2*hammingDist x (c i)+T-Fintype.card J)/w), Nat.lt_succ_of_le (min_le_left ..)⟩

theorem code_close (c : Fin m → J → F) {T w : ℕ} (pos : 0<w)
    {x y : J → F} (hx : x∈Green53AlignedBallPatterns.slab c T)
    (hy : y∈Green53AlignedBallPatterns.slab c T)
    (eq : distanceCode c T w x=distanceCode c T w y) (i : Fin m) :
    |rowScore (c i) x-rowScore (c i) y| ≤ w-1 := by
  classical
  let a := 2*hammingDist x (c i)+T-Fintype.card J
  let b := 2*hammingDist y (c i)+T-Fintype.card J
  have h₁ := (Green53AlignedBallPatterns.mem_slab c x).1 hx i
  have h₂ := (Green53AlignedBallPatterns.mem_slab c y).1 hy i
  obtain ⟨xl,xr⟩ := h₁
  obtain ⟨yl,yr⟩ := h₂
  have ca : a≤2*T := by dsimp [a]; omega
  have cb : b≤2*T := by dsimp [b]; omega
  have values := congrArg Fin.val (congrFun eq i)
  change min (2*T/w) (a/w)=min (2*T/w) (b/w) at values
  rw [min_eq_right (Nat.div_le_div_right ca),min_eq_right (Nat.div_le_div_right cb)] at values
  have ea := Nat.mod_add_div a w
  have eb := Nat.mod_add_div b w
  rw [values] at ea
  have ra := Nat.mod_lt a pos
  have rb := Nat.mod_lt b pos
  have bounds : 2*hammingDist x (c i) ≤ 2*hammingDist y (c i)+(w-1) ∧
      2*hammingDist y (c i) ≤ 2*hammingDist x (c i)+(w-1) := by
    dsimp [a,b] at *
    omega
  have r₁ : 2*(hammingDist x (c i):ℝ) ≤ 2*(hammingDist y (c i):ℝ)+((w-1:ℕ):ℝ) := by exact_mod_cast bounds.1
  have r₂ : 2*(hammingDist y (c i):ℝ) ≤ 2*(hammingDist x (c i):ℝ)+((w-1:ℕ):ℝ) := by exact_mod_cast bounds.2
  have wp : 1≤w := pos
  rw [rowScore,Green53AlignedBallPatterns.spin_distance, rowScore,Green53AlignedBallPatterns.spin_distance, abs_le]
  rw [Nat.cast_sub wp,Nat.cast_one] at r₁ r₂
  constructor <;> linarith

theorem box_collisions (c : Fin m → J → F) (T w : ℕ) (pos : 0<T)
    (large : 2*m*Fintype.card J ≤ T^2) :
    (2^Fintype.card J)^2 ≤ 4*(2*T/w+1)^m *
      (sameCode (Green53AlignedBallPatterns.slab c T) (distanceCode c T w)).card := by
  have half := energy_box c T pos large
  have pairs := collision_mass (Green53AlignedBallPatterns.slab c T) (distanceCode c T w)
  simp only [Fintype.card_fun,Fintype.card_fin] at pairs
  calc
    _ ≤ (2*(Green53AlignedBallPatterns.slab c T).card)^2 := Nat.pow_le_pow_left half _
    _ = 4*(Green53AlignedBallPatterns.slab c T).card^2 := by ring
    _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 pairs
end Green53AlignedGaussianWindows

#print axioms Green53AlignedGaussianWindows.distanceCode
#print axioms Green53AlignedGaussianWindows.code_close
#print axioms Green53AlignedGaussianWindows.box_collisions
