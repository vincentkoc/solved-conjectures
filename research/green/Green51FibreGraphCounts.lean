import Green51FibreSingletonCounts
import Green51MarkedSlotLift
import Green51MarkedSumFibres

/-! # Singleton fibres of actual sumsets at every stage of a slope construction -/

open Finset Module
open scoped Classical Pointwise
namespace Green51FibreLaws
open Green51SlopeFibres Green51QuotientLifts
local notation "F" => ZMod 2

structure Graph (m : ℕ) where
  points : Finset (Cube (6*m-4))
  project : Cube (6*m-4) →ₗ[F] Cube (2*m-2)
  size : points.card=2^m
  full : (points+points).image project=univ
  flat : maxCosetDim F (Cube (6*m-4)) ↑(points+points)=2
  guarantee : Green51.guaranteedMaxCosetDim (6*m-4) (points.dens:ℝ)=2

def singleTargets {m : ℕ} (g : Graph m) :=
  (univ.filter (fun w => fibre g.points g.project w=1)).card

theorem realize {m : ℕ} (p : Stage m) (bits : 3 ≤ m) :
    ∃ g : Graph m, singleTargets g+1=single p ∧
      ∀ w, fibre g.points g.project w=mass p.label w/2+if w=0 then 1 else 0 := by
  have build := lift_list bits p.label
  dsimp only at build
  rw [show 4*m-2+(2*m-2)=6*m-4 by omega] at build
  obtain ⟨a,P,mark,cap⟩ := build
  let A := univ.image a
  have size : A.card=2^m := (card_image_of_injective _ a.injective).trans (card_univ.trans (Fintype.card_fin _))
  have big : 5≤2^m := (show 5≤2^3 by decide).trans (Nat.pow_le_pow_right (by decide) bits)
  have connect (w : Cube (2*m-2)) : fibre A P w=mass p.label w/2+if w=0 then 1 else 0 := by
    have cardI : 5≤Fintype.card (Fin (2^m)) := by simpa using big
    rw [fibre_pairs a P p.label mark cardI w cap,twice_oriented]
    simp
  have flat := two_of_avoid A (by omega) cap
  have cover : (A+A).image P=univ := eq_univ_of_forall (fun w => by
    have low := p.cover w
    have pos : 0 < fibre A P w := by rw [connect];omega
    obtain ⟨z,hz⟩ := card_pos.mp pos
    exact mem_image.mpr ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)
  let g : Graph m := ⟨A,P,size,cover,flat,guarantee_of_two A (by omega) flat⟩
  refine ⟨g,?_,connect⟩
  have point (w : Cube (2*m-2)) : oneTest (fibre A P w)+(if w=0 then 1 else 0) =
      oneTest (mass p.label w/2) := by
    by_cases h : w=0
    · subst w;simp [connect,p.origin,oneTest]
    · simp [connect,h]
  have eq := sum_congr (s₁:=(univ:Finset (Cube (2*m-2)))) rfl (fun w _ => point w)
  simp [g,singleTargets,single,weighted,oneTest,sum_add_distrib] at eq ⊢
  exact_mod_cast eq

end Green51FibreLaws
#print axioms Green51FibreLaws.realize
