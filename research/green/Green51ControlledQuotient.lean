import Green51MarkedSlotLift
import Green51MarkedSumFibres
import Green51SlopeFibreStatistics

/-! # A full optimal quotient with controlled fibre sizes and affine dimension two -/

open Finset Module Green51QuotientLifts
open scoped Classical Pointwise
namespace Green51SlopeFibres
local notation "F" => ZMod 2

/-- A family and one projection witnessing all the estimates at once. -/
structure Witness (m : ℕ) where
  points : Finset (Cube (6*m-4))
  project : Cube (6*m-4) →ₗ[F] Cube (2*m-2)
  size : points.card=2^m
  full : (points+points).image project=univ
  flat : maxCosetDim F (Cube (6*m-4)) (↑(points+points):Set _) = 2
  guarantee : Green51.guaranteedMaxCosetDim (6*m-4) (points.dens:ℝ) = 2
  origin : fibre points project 0 = 2
  range : ∀ w, 1≤fibre points project w ∧ fibre points project w≤1+2^((m-1)/2)
  attains : ∃ w, fibre points project w=1+2^((m-1)/2)
  peaks : (tall (fibre points project) (2^((m-1)/2))).card=2^m-2^(m/2)
  tails : ∀ h, 0<h → (tall (fibre points project) h).card*h^2≤(2^m)^2
  moment : (2^m)^2*Nat.log 2 m≤8*(dispersion (fibre points project)-1) ∧
    2*(dispersion (fibre points project)-1)≤(2^m)^2*Nat.log 2 m

theorem controlled_image (m : ℕ) (bits : 3 ≤ m) : Nonempty (Witness m) := by
  obtain ⟨p⟩ := profiles m (by omega)
  have build := lift_list bits p.label
  dsimp only at build
  rw [show 4*m-2+(2*m-2)=6*m-4 by omega] at build
  obtain ⟨a,P,mark,cap⟩ := build
  let A := univ.image a
  have size : A.card=2^m := (card_image_of_injective _ a.injective).trans (card_univ.trans (Fintype.card_fin _))
  have big : 5≤2^m := (show 5≤2^3 by decide).trans (Nat.pow_le_pow_right (by decide) bits)
  have connect (w : Cube (2*m-2)) : 2*fibre A P w=mass p.label w+if w=0 then 2 else 0 := by
    have cardI : 5≤Fintype.card (Fin (2^m)) := by simpa using big
    rw [fibre_pairs a P p.label mark cardI w cap,twice_oriented]
    split_ifs <;> omega
  have origin : fibre A P 0 = 2 := by
    have e := connect 0
    simp [p.origin] at e
    omega
  obtain ⟨range,hit,tailBound,eqE⟩ := lift_statistics bits p (fibre A P) connect
  have flat := two_of_avoid A (by omega) cap
  have cover : (A+A).image P=univ := eq_univ_of_forall (fun w => by
    obtain ⟨z,hz⟩ := card_pos.mp (range w).1
    exact mem_image.mpr ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)
  have lo := p.lower
  have hi := p.upper
  rw [Nat.mul_assoc 2] at hi
  exact ⟨⟨A,P,size,cover,flat,guarantee_of_two A (by omega) flat,origin,range,hit,
    count_peaks bits p _ connect,tailBound,by omega,by omega⟩⟩

end Green51SlopeFibres
#print axioms Green51SlopeFibres.controlled_image
