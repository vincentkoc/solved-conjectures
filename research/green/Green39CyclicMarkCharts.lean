import Green39GapMarkFootprints
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-! # Rectification of the two empty windows on a cyclic group -/

open Finset Green39GapMarkFootprints

namespace Green39CyclicMarkCharts

def block {p : ℕ} (z : ZMod p) (x : ℤ) (a b : ℕ) : Finset (ZMod p) :=
  (vacant x a b).image fun y : ℤ => z + (y : ZMod p)

private theorem inj {p : ℕ} (z : ZMod p) (lo hi : ℤ) (width : hi-lo < p) :
    Set.InjOn (fun y : ℤ => z + (y : ZMod p)) (Set.Icc lo hi) := by
  intro u hu v hv e
  have d := (ZMod.intCast_eq_intCast_iff_dvd_sub u v p).mp (add_left_cancel e)
  have small : |v-u| < (p:ℤ) := abs_lt.mpr (by
    obtain ⟨_,_⟩ := hu
    obtain ⟨_,_⟩ := hv
    omega)
  have zero := Int.eq_zero_of_abs_lt_dvd d small
  omega

private theorem bounded {x y : ℤ} {a b : ℕ} (hy : y ∈ vacant x a b) :
    x-a ≤ y ∧ y ≤ x+b := mem_Icc.mp (mem_erase.mp hy).2

theorem in_chart {p : ℕ} (z : ZMod p) (lo hi x u : ℤ) (a b : ℕ)
    (width : hi-lo < p) (keep_left : lo ≤ x-a) (keep_right : x+b ≤ hi)
    (inside : u ∈ Set.Icc lo hi) :
    z+(u:ZMod p) ∈ block z x a b ↔ u ∈ vacant x a b := by
  constructor
  · intro h
    obtain ⟨y, hy, eq⟩ := mem_image.mp h
    have bys := bounded hy
    have same := inj z lo hi width (show y ∈ Set.Icc lo hi from ⟨by omega, by omega⟩) inside eq
    rwa [← same]
  · intro h
    exact mem_image.mpr ⟨u, h, rfl⟩

theorem size {p : ℕ} (z : ZMod p) (x : ℤ) (a b : ℕ) (room : a+b < p) :
    (block z x a b).card = a+b := by
  have i := inj z (x-a) (x+b) (by omega)
  rw [block, card_image_of_injOn (i.mono (fun _ h => bounded h)), Green39GapMarkFootprints.size]

theorem clash {p : ℕ} (z : ZMod p) (a b c e h m : ℕ)
    (room : 4*m < p) (positive : 0<h) (gap : h ≤ 2*m)
    (la : a ≤ m) (rb : b ≤ m) (lc : c ≤ m) (re : e ≤ m) :
    (z+(h:ZMod p) ∈ block z 0 a b ∨ z ∈ block z h c e) ↔ h ≤ b ∨ h ≤ c := by
  have left := in_chart z (-(m:ℤ)) (3*m) 0 h a b (by omega) (by omega) (by omega)
    ⟨by omega, by omega⟩
  have right := in_chart z (-(m:ℤ)) (3*m) h 0 c e (by omega) (by omega) (by omega)
    ⟨by omega, by omega⟩
  simp only [Int.cast_natCast, Int.cast_zero, add_zero] at left right
  rw [left, right]
  simp only [vacant, mem_erase, mem_Icc]
  omega

theorem loss {p : ℕ} (z : ZMod p) (x : ℤ) (a b c e h m : ℕ)
    (room : 4*m < p) (gap : h ≤ 2*m)
    (la : a ≤ m) (rb : b ≤ m) (lc : c ≤ m) (re : e ≤ m) :
    ((block z (x+h) c e) \ (block z x a b)).card =
      ((vacant (x+h) c e) \ (vacant x a b)).card := by
  let f := fun y : ℤ => z + (y : ZMod p)
  let B := vacant x a b
  let C := vacant (x+h) c e
  have big := inj z (x-m) (x+3*m) (by omega)
  have bin {y : ℤ} (hy : y ∈ B) : y ∈ Set.Icc (x-m) (x+3*m) := by
    have r := bounded hy
    constructor <;> omega
  have cin {y : ℤ} (hy : y ∈ C) : y ∈ Set.Icc (x-m) (x+3*m) := by
    have r := bounded hy
    constructor <;> omega
  have both : Set.InjOn f ((B : Set ℤ) ∪ (C : Set ℤ)) :=
    big.mono (fun _ hy => hy.elim bin cin)
  have eq := image_inter_of_injOn B C both
  have sub : Set.InjOn f (↑(B∩C) : Set ℤ) := big.mono (fun _ hy => bin (mem_inter.mp hy).1)
  change ((C.image f) \ (B.image f)).card = (C \ B).card
  rw [card_sdiff, card_sdiff, ← eq, card_image_of_injOn sub,
    card_image_of_injOn (big.mono (fun _ hy => cin hy))]

theorem shift {p : ℕ} (z : ZMod p) (x h : ℤ) (a b : ℕ) :
    block z (x+h) a b = block (z+(h:ZMod p)) x a b := by
  ext v
  constructor
  · intro hv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    apply mem_image.mpr
    refine ⟨y-h, ?_, ?_⟩
    · simp only [vacant, mem_erase, mem_Icc] at hy ⊢
      omega
    · push_cast
      abel
  · intro hv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    apply mem_image.mpr
    refine ⟨y+h, ?_, ?_⟩
    · simp only [vacant, mem_erase, mem_Icc] at hy ⊢
      omega
    · push_cast
      abel

/-- The interaction between two marked intervals is supported on a signed
displacement of absolute value at most twice the largest radius. -/
theorem remote {p : ℕ} {z y : ZMod p} (a b c e m : ℕ)
    (la : a ≤ m) (rb : b ≤ m) (lc : c ≤ m) (re : e ≤ m)
    (far : ∀ h : ℤ, -(2*(m:ℤ)) ≤ h → h ≤ 2*m → y ≠ z+(h:ZMod p)) :
    z ∉ block y 0 c e ∧ y ∉ block z 0 a b ∧
      Disjoint (block z 0 a b) (block y 0 c e) := by
  constructor
  · intro hit
    obtain ⟨j, hj, eq⟩ := mem_image.mp hit
    have t := bounded hj
    apply far (-j) (by omega) (by omega)
    rw [← eq, Int.cast_neg]
    abel
  constructor
  · intro hit
    obtain ⟨i, hi, eq⟩ := mem_image.mp hit
    have t := bounded hi
    exact far i (by omega) (by omega) eq.symm
  · apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    obtain ⟨j, hj, eq⟩ := mem_image.mp hw
    have t := bounded hi
    have u := bounded hj
    apply far (i-j) (by omega) (by omega)
    rw [Int.cast_sub, ← add_sub_assoc, ← eq, add_sub_cancel_right]

#print axioms remote
#print axioms in_chart
#print axioms size
#print axioms clash
#print axioms loss
#print axioms shift

end Green39CyclicMarkCharts
