import CunninghamJonesSmoothSuccessorBudget

/-! The orbit order and all valid quotient weights descend to any divisor
of the normalized period. This lets a finite bank of seven periods cover
the mixed smooth successors. -/

namespace CunninghamChain.CyclicJones.SmoothFold
open Polynomial Finset
open scoped Polynomial

theorem orbit_positive {D : ℕ} (pos : 0<D) (C z : ℤ) : 0<orbitSize D C z :=
  Nat.div_pos (Nat.le_of_dvd pos (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ pos)

private theorem order_int {D : ℕ} (nz : D≠0) (u : ℤ) :
    addOrderOf (u:ZMod D)=D/D.gcd u.natAbs := by
  cases u with
  | ofNat n => change addOrderOf (((n:ℕ):ℤ):ZMod D)=D/D.gcd n
               rw [Int.cast_natCast,ZMod.addOrderOf_coe _ nz]
  | negSucc n =>
    simp only [Int.cast_negSucc,Int.natAbs_negSucc,addOrderOf_neg]
    simpa only [Nat.cast_add,Nat.cast_one] using ZMod.addOrderOf_coe (n+1) nz

theorem orbit_divides {d D : ℕ} (dpos : 0<d) (Dpos : 0<D) (div : d∣D) (C : ℕ) (z : ℤ) :
    orbitSize d (C%d:ℕ) z∣orbitSize D C z := by
  let π := ZMod.castHom div (ZMod d)
  have h := addOrderOf_map_dvd π.toAddMonoidHom (((z-(C:ℤ)):ℤ):ZMod D)
  have eq : π (((z-(C:ℤ)):ℤ):ZMod D)=(((z-((C%d:ℕ):ℤ)):ℤ):ZMod d) := by
    rw [map_intCast]
    push_cast
    rfl
  change addOrderOf (π (((z-(C:ℤ)):ℤ):ZMod D))∣addOrderOf (((z-(C:ℤ)):ℤ):ZMod D) at h
  rw [eq,order_int dpos.ne',order_int Dpos.ne'] at h
  exact h

theorem descend_window {d D w j : ℕ} {g : ℤ[X]} {C : ℕ} (pos : 0<d) (big : 0<D)
    (div : d∣D) (win : Window D w C g j) : Window d w (C%d:ℕ) g j := by
  have le (z : ℤ) := Nat.le_of_dvd (orbit_positive big C z) (orbit_divides pos big div C z)
  have weightLe (s : ℕ) (z : ℤ) : weight d s (C%d:ℕ) z≤weight D s C z := by
    by_cases h : s∣orbitSize d (C%d:ℕ) z
    · simp only [weight,if_pos h,if_pos (h.trans (orbit_divides pos big div C z)),le_refl]
    · simp only [weight,if_neg h,Nat.zero_le]
  refine ⟨fun i hi => (Nat.mul_le_mul_right _ (le i)).trans (win.left i hi),
    fun i hi => (Nat.mul_le_mul_right _ (le _)).trans (win.right i hi),?_⟩
  intro s sd n hn
  apply le_trans _ (win.budget s (sd.trans div) n hn)
  apply sum_le_sum
  intro i _
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (weightLe s i)) (Nat.mul_le_mul_right _ (weightLe s _))

#print axioms orbit_divides
#print axioms descend_window
end CunninghamChain.CyclicJones.SmoothFold
