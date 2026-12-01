import Erdos34IdentityDivisorFibres
import Erdos34DensityDisplacement

/-! Bounded mean squared displacement preserves near-quadratic lower growth
as well as subquadratic upper growth. The estimate is uniform over the
permutations and allows their number of affine pieces to grow. -/

open Finset Filter Erdos34 Erdos34PrefixExcessEnergy Erdos34MeanSquareDisorder
  Erdos34IdentityDivisorFibres

namespace Erdos34NearQuadraticDisplacements

def constant (C : ℕ) : ℕ := 18*(18*(C+1)+1)

theorem finite_lower {n : ℕ} (hn : 2≤n) (p : Equiv.Perm (Fin n)) (C : ℕ)
    (bound : energy p ≤ (C:ℤ)*n) :
    n^2 ≤ constant C*(peak n)^2*(consecutiveSums n p).card := by
  let D := peak n
  let A := (consecutiveSums n p).card
  let B := (consecutiveSums n (Equiv.refl _)).card
  let H := 9*(C+1)*D
  let E := (exceptional p H).card
  have hp : 1≤D := by
    have h := le_sup (s:=range ((2*n+2)^2)) (f:=fun z : ℕ => z.divisors.card)
      (b:=1) (mem_range.mpr (by nlinarith))
    simpa only [D,peak,Nat.divisors_one,card_singleton] using h
  have idB : n^2 ≤ 9*(B*D) := by
    have h := identity_lower (n/2) n (by omega)
    change (n/2)^2 ≤ B*D at h
    have w : n ≤ 3*(n/2) := by omega
    calc
      _ ≤ (3*(n/2))^2 := Nat.pow_le_pow_left w 2
      _ = 9*((n/2)^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 9 h
  have cost : 2*(H+1)*E≤C*n := by exact_mod_cast (budget p H).trans bound
  have small : 18*D*E≤n := by
    apply le_of_mul_le_mul_left (a:=C+1) _ (by omega)
    calc
      (C+1)*(18*D*E) = 2*H*E := by dsimp [H]; ring
      _ ≤ 2*(H+1)*E := by gcongr; omega
      _ ≤ C*n := cost
      _ ≤ (C+1)*n := by gcongr; omega
  have both : B≤A*(2*H+1)+E*n := (two_way p H).2
  have s1 := Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right D both)
  have s2 := Nat.mul_le_mul_right n small
  have half : n^2 ≤ 18*D*A*(2*H+1) := by nlinarith only [idB,s1,s2]
  have fac : 2*H+1 ≤ (18*(C+1)+1)*D := by dsimp [H]; nlinarith only [hp]
  calc
    _ ≤ _ := half
    _ ≤ 18*D*A*((18*(C+1)+1)*D) := Nat.mul_le_mul_left _ fac
    _ = _ := by dsimp [D,A,constant]; ring

theorem near_quadratic (k C : ℕ) (hk : 0<k) :
    ∀ᶠ n : ℕ in atTop, ∀ p : Equiv.Perm (Fin n), energy p ≤ (C:ℤ)*n →
      n^(2*k-1) ≤ (consecutiveSums n p).card^k := by
  let U := ((8*k)^(8*k))^(2^(8*k))
  let V := (constant C)^(4*k)*U*16
  filter_upwards [eventually_ge_atTop (max 2 V)] with n hn
  intro p hE
  have hn2 : 2≤n := (le_max_left _ _).trans hn
  have hv : V≤n^2 := (le_max_right _ _).trans (hn.trans (by nlinarith))
  let A := (consecutiveSums n p).card
  let D := peak n
  have bnd : D^(8*k) ≤ U*(16*n^2) := by
    apply (peak_pow n (8*k) (by omega)).trans (Nat.mul_le_mul_left _ ?_)
    calc
      _ ≤ (4*n)^2 := Nat.pow_le_pow_left (by omega) 2
      _ = _ := by ring
  have pow := Nat.pow_le_pow_left (finite_lower hn2 p C hE) (4*k)
  have initial : n^(8*k) ≤ (constant C)^(4*k)*D^(8*k)*A^(4*k) := by
    simpa only [mul_pow,←pow_mul,show 2*(4*k)=8*k by omega] using pow
  have result : n^(8*k) ≤ n^4*A^(4*k) := by
    calc
      _ ≤ _ := initial
      _ ≤ (constant C)^(4*k)*(U*(16*n^2))*A^(4*k) := by gcongr
      _ = V*n^2*A^(4*k) := by dsimp [V]; ring
      _ ≤ n^2*n^2*A^(4*k) := by gcongr
      _ = _ := by ring
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (Nat.zero_le _)
  rw [←pow_mul,←pow_mul,mul_comm k 4]
  apply le_of_mul_le_mul_left (a:=n^4) _ (by positivity)
  rw [←pow_add,show 4+(2*k-1)*4=8*k by omega]
  exact result

end Erdos34NearQuadraticDisplacements
