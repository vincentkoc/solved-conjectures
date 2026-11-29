import Green53PinnedHammingRows
import Green53CommonOuterFlats

/-! # Common affine translates avoiding several agreement tails -/

open scoped Pointwise

open Finset
namespace Green53BasisHoles

local notation "F" => ZMod 2

theorem prescribed_directions {n K : ℕ} {J : Type*} [DecidableEq J]
    (a : J → Cube n →ₗ[F] F) (P : Finset J) (N : Fin K → Finset J) (u c : J → F)
    (s t l : ℕ) (apart : ∀ i, Disjoint P (N i)) (length : ∀ i, (N i).card = l)
    (indep : independent_readings a (P.card+t)) (H : Submodule F (Cube n))
    (dir : H ≤ (coordinate_map a P).ker)
    (budget : K * Nat.card H * l.choose t < 2^t * s.choose t) :
    ∃ x ∈ cylinder a P u, ∀ h ∈ H, ∀ i, (agreeing_bits a (N i) c (x+h)).card < s := by
  classical
  let pool := cylinder a P u
  let B (i : Fin K) := pool.filter fun x => s ≤ (agreeing_bits a (N i) c x).card
  let d := s.choose t * 2^t
  have bd (i : Fin K) : (B i).card * d ≤ pool.card * l.choose t := by
    simpa only [B,d,pool,Nat.mul_assoc,length] using pinned_row a P (N i) (apart i) u c s t indep
  have sum_bd : (∑ i, (B i).card) * d ≤ K*(pool.card*l.choose t) := by
    rw [sum_mul]
    simpa using sum_le_sum (s:=univ) (fun i _ => bd i)
  have pos : 0 < pool.card := by
    rw [show pool.card=2^(n-P.card) from cylinder_count a P (indep P (by omega)) u]
    positivity
  have small : (H : Set (Cube n)).toFinset.card * (∑ i, (B i).card) < pool.card := by
    have ch : (H : Set (Cube n)).toFinset.card = Nat.card H := by simp [Nat.card_eq_fintype_card]
    rw [ch]
    apply Nat.lt_of_mul_lt_mul_right (a:=d)
    calc
      _ ≤ Nat.card H * (K*(pool.card*l.choose t)) := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (Nat.card H) sum_bd
      _ < pool.card * d := by
        simpa only [d,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left budget pos
  obtain ⟨x,hx,avoid⟩ := translate_avoids_union pool (H : Set (Cube n)).toFinset univ B small
  refine ⟨x,hx,?_⟩
  intro h hh i
  apply Nat.lt_of_not_ge
  intro bad
  apply avoid h (Set.mem_toFinset.mpr hh) i (mem_univ i)
  apply mem_filter.mpr
  refine ⟨?_,bad⟩
  have pinned := (mem_filter.mp (show x ∈ cylinder a P u from hx)).2
  have hk := LinearMap.mem_ker.mp (dir hh)
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun j hj => ?_⟩
  have eqj : a j h = 0 := congrFun hk ⟨j,hj⟩
  rw [map_add,eqj,add_zero,pinned j hj]

end Green53BasisHoles

#print axioms Green53BasisHoles.prescribed_directions
