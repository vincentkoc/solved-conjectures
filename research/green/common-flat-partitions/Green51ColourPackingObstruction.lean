import Green51DisjointSubbasisBudget

/-! # Impossibility above the joint growth boundary -/

open scoped Pointwise

open Finset Filter Real Green50Downsets
open scoped Topology
namespace Green51ColouredSubbases

theorem binary_room {n L t : ℕ} (hn : 2≤n) {A : Finset (Cube n)} (ok : packed A 1 L t) :
    L^2*(t+1) ≤ 2^n := by
  have bound := packing_bound (by omega : 1<n) ok
  have total : A.card≤2^n := by simpa [Cube] using card_le_univ A
  have hp : 2*2^(n-1)=2^n := by
    rw [←Nat.pow_succ'];congr 1;omega
  apply Nat.le_of_mul_le_mul_right (c:=2^n)
  · calc L^2*(t+1)*2^n = L^2*((2*t+2)*2^(n-1)) := by rw [←hp];ring
         _ ≤ A.card^2 := bound
         _ ≤ (2^n)^2 := Nat.pow_le_pow_left total _
         _ = _ := by ring
  · positivity

theorem above_boundary (A : (n : ℕ) → Finset (Cube n)) (L t : ℕ → ℕ) (a b : ℝ)
    (gap : log 2<2*b+a) (posL : ∀ᶠ n in atTop,0<L n)
    (hL : Tendsto (fun n : ℕ => log (L n:ℝ)/n) atTop (𝓝 b))
    (ht : Tendsto (fun n : ℕ => log ((t n:ℝ)+1)/n) atTop (𝓝 a)) :
    ∀ᶠ n in atTop,¬packed (A n) 1 (L n) (t n) := by
  have total := (hL.const_mul 2).add ht
  filter_upwards [total.eventually_const_lt gap,posL,eventually_ge_atTop 2] with n hl lp hn ok
  have room := binary_room hn ok
  have cast : (L n:ℝ)^2*((t n:ℝ)+1) ≤ (2:ℝ)^n := by exact_mod_cast room
  have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have pos' : 0<(L n:ℝ) := by exact_mod_cast lp
  have cmp := Real.log_le_log (by positivity) cast
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at cmp
  change log 2 < 2*(log (L n:ℝ)/n)+log ((t n:ℝ)+1)/n at hl
  field_simp at hl
  norm_num only [Nat.cast_ofNat] at cmp
  nlinarith only [cmp,hl]

end Green51ColouredSubbases

#print axioms Green51ColouredSubbases.binary_room
#print axioms Green51ColouredSubbases.above_boundary
