import CunninghamJonesRungeCoprime
import CunninghamJonesRungeIntegralValues
import CunninghamJonesQuadraticConjugateWitness

/-! Vanishing trace and geometric linear coefficient force divisibility of a fixed integer. -/
open Polynomial Finset
open CunninghamChain.JonesQuadraticTrace
namespace CunninghamChain.JonesRunge

theorem congruence_bound {k : ℕ} (hk : 1 ≤ k) (s : ℤ) (b : ℕ)
    (tr : trace s b (coefficients (truncation (k+1)))=0)
    (lin : (pair s (b:ℤ) (0::List.replicate (2*(k+1)) 1)).2=0) :
    b ≤ (2*obstruction k).natAbs := by
  let f:=Int.castRingHom (ZMod b)
  let e:=eval₂RingHom f (s:ZMod b)
  have evC (a : ℤ) : e (C a)=f a := eval₂_C ..
  have evX : e X=(s:ZMod b) := eval₂_X ..
  have zero : ((b:ℤ):ZMod b)=0 := by simp
  have T:=trace_mod s b zero (coefficients (truncation (k+1)))
  rw [tr,Int.cast_zero,truncation_head,value_coefficients] at T
  have H:=congrArg e (twice_half k)
  change e (2*half k)=e (truncation (k+1)+C (oddProduct (k+1))) at H
  rw [map_mul,map_ofNat,map_add] at H
  have hhalf : 2*e (half k)=0 := by
    rw [H,evC]
    change (truncation (k+1)).eval₂ f _ + f (oddProduct (k+1))=0
    exact (add_comm ..).trans T.symm
  have G:=zero_linear s b zero (List.replicate (2*(k+1)) 1)
  rw [lin,Int.cast_zero,ones_value] at G
  have hgeom : e ((X+1)*evenSum k)=0 := by
    rw [←paired_sum,map_sum]
    simpa only [map_pow,evX] using G.symm
  let d:=1+(evenSum k).natDegree
  have bound : ((X+1)*evenSum k).natDegree ≤ d := by
    calc _ ≤ (X+(1:ℤ[X])).natDegree+(evenSum k).natDegree := natDegree_mul_le
         _ = d := congrArg (·+(evenSum k).natDegree) (natDegree_X_add_C (1:ℤ))
  obtain ⟨a,c,_,_,ac⟩:=exists_mul_add_mul_eq_C_resultant ((X+1)*evenSum k) (half k)
    bound (Nat.le_succ (half k).natDegree) (Or.inl (by dsimp [d];omega))
  have id:=congrArg e ac
  simp only [map_add,map_mul,hgeom,zero_mul,zero_add,evC] at id
  change e (half k)*e c=f (obstruction k) at id
  have div : f (2*obstruction k)=0 := by
    rw [map_mul,map_ofNat,←id,←mul_assoc,hhalf,zero_mul]
  have intdv : (b:ℤ) ∣ 2*obstruction k := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp div
  have pos := Int.natAbs_pos.mpr (mul_ne_zero (by decide : (2:ℤ)≠0) (obstruction_ne_zero hk))
  exact Nat.le_of_dvd pos (by simpa using Int.natAbs_dvd_natAbs.mpr intdv)

theorem geometric_linear_zero {s b : ℤ} {z : ℂ} (zz : z^2=(s:ℂ)*z-b) (nz : z.im≠0)
    (n m : ℕ) (root : (m:ℂ)+z*value z (List.replicate n 1)=0) :
    (pair s b (0::List.replicate n 1)).2=0 := by
  have h:=value_pair s b z zz (0::List.replicate n 1)
  rw [show value z (0::List.replicate n 1)=z*value z (List.replicate n 1) by
    simp only [value,Int.cast_zero,zero_add]] at h
  rw [h] at root
  have hi:=congrArg Complex.im root
  simp [Complex.add_im,Complex.mul_im] at hi
  rcases hi with h|h
  · exact_mod_cast h
  · exact (nz h).elim

#print axioms congruence_bound
end CunninghamChain.JonesRunge
