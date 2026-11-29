import Erdos478DistinctMidpointMagnitudes
import Erdos478ExceptionalMidpointValues

/-! # A single integer determinant detects unforced modular collisions -/
namespace Erdos478.CentralWindows
open Finset
open scoped Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime]

private theorem sign_four (j : ℕ) : ((-1:ZMod p)^j)^4=1 := by
  rw [←pow_mul,Nat.mul_comm,pow_mul]
  norm_num

theorem fourth_read (odd : p%2=1) (hp : 3<p) (x : Mark) (fit : depth x≤middle p) :
    ((coord x).2*(value p x):ZMod p)^4=((coord x).1:ZMod p)^4 := by
  have phase4 := phase_four odd
  have dp := double_middle odd
  rcases x with i|⟨b,k⟩
  · change ((corePair i).2*value p (.inl i):ZMod p)^4=_
    rw [core_read odd hp]
    fin_cases i <;> norm_num [coreScaled,coord,corePair,mul_pow,phase4]
  · cases b
    · simp [coord,largePair,value,index,largeIndex]
    · change k+3≤middle p at fit
      have w := ParityProducts.reflected_factorials (p:=p) (k+3) (by omega)
      simpa [coord,largePair,value,index,largeIndex] using (congrArg (fun t : ZMod p => t^4) w).trans (sign_four _)
    · have w := right_coordinates (p:=p) odd (k+2)
      change ((↑(2^(k+2):ℕ):ZMod p)*↑(middle p+(k+2)).factorial)^4=_
      rw [Nat.cast_pow,Nat.cast_ofNat,mul_comm,w,mul_pow,phase4,one_mul]
      rfl
    · change k+2≤middle p at fit
      have w := left_coordinates (p:=p) odd fit
      change ((↑(oddProduct (k+2)):ZMod p)*↑(middle p-(k+2)).factorial)^4=((↑(2^(k+2):ℕ)):ZMod p)^4
      rw [mul_comm,w,mul_pow,mul_pow,sign_four,phase4,one_mul,one_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem prime_divides (odd : p%2=1) (hp : 3<p) {x y : Mark} (hx : depth x≤middle p) (hy : depth y≤middle p)
    (eq : value p x=value p y) : p∣(determinant x y).natAbs := by
  have m := fourth_read odd hp x hx
  have n := fourth_read odd hp y hy
  have z : ((determinant x y:ℤ):ZMod p)=0 := by
    simp only [determinant,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_natCast,mul_pow]
    rw [←m,←n,eq];ring
  exact Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)

theorem unforced {x y : Mark} {H : ℕ} (odd : p%2=1) (hp : 3<p)
    (hx : x∈marks p H) (hy : y∈marks p H) (ne : x≠y) (eq : value p x=value p y) : determinant x y≠0 := by
  intro zero
  have c := (determinant_zero ..).mp zero
  rcases x with i|⟨b,k⟩ <;> rcases y with j|⟨d,l⟩
  · exact ne (congrArg Sum.inl (same_core odd hp (inl_mem_disjSum.mp hx) (inl_mem_disjSum.mp hy) c eq))
  · exact large_ne_core d l i c.symm
  · exact large_ne_core b k j c
  · exact ne (congrArg Sum.inr (large_pair_injective c))

#print axioms fourth_read
#print axioms prime_divides
#print axioms unforced
end
end Erdos478.CentralWindows
