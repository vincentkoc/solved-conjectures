import Erdos478CentralCollisionDeterminants
import Erdos478CanonicalCentralWindows

/-! # Heights and effective separation for genuine midpoint collisions -/
namespace Erdos478.CentralWindows
open Finset
open scoped Classical
noncomputable section

def radius (x y : Mark) := max (depth x) (depth y)
def majorant (r : ℕ) := (2*(r+1))^(9*r)

theorem odd_product_bound {j r : ℕ} (h : j≤r) : oddProduct j≤(2*(r+1))^j := by
  induction j with
  | zero => simp [oddProduct]
  | succ j ih =>
    rw [oddProduct,pow_succ]
    exact Nat.mul_le_mul (ih (by omega)) (by omega)

theorem coordinates_bound {x : Mark} {r : ℕ} (h : depth x≤r) :
    (coord x).1≤(2*(r+1))^r ∧ (coord x).2≤(2*(r+1))^r := by
  let B := 2*(r+1)
  have bp : 0<B := by dsimp [B];omega
  have hr := (depth_pos x).trans_le h
  have big : 2≤B^r := (show 2≤B by dsimp [B];omega).trans (by simpa only [pow_one] using Nat.pow_le_pow_right bp hr)
  have f {j : ℕ} (le : j≤r) : j.factorial≤B^r :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (show j≤B by dsimp [B];omega) _).trans (Nat.pow_le_pow_right bp le))
  have o {j : ℕ} (le : j≤r) : oddProduct j≤B^r := (odd_product_bound le).trans (Nat.pow_le_pow_right bp le)
  have t {j : ℕ} (le : j≤r) : 2^j≤B^r :=
    (Nat.pow_le_pow_left (show 2≤B by dsimp [B];omega) _).trans (Nat.pow_le_pow_right bp le)
  rcases x with i|⟨b,k⟩
  · have ⟨a,e⟩ := (by decide : ∀ j : Fin 7,(corePair j).1≤2 ∧ (corePair j).2≤2) i
    exact ⟨a.trans big,e.trans big⟩
  · cases b
    · exact ⟨f h,Nat.le_trans (by decide : 1≤2) big⟩
    · exact ⟨Nat.le_trans (by decide : 1≤2) big,f h⟩
    · exact ⟨o h,t h⟩
    · exact ⟨t h,o h⟩

theorem determinant_bound {x y : Mark} {r : ℕ} (hx : depth x≤r) (hy : depth y≤r) :
    (determinant x y).natAbs≤majorant r := by
  let B := 2*(r+1)
  have a := coordinates_bound hx
  have b := coordinates_bound hy
  have bound {u v : ℕ} (h : u≤B^r) (k : v≤B^r) : (u*v)^4≤B^(8*r) := by
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul h k) 4).trans_eq
    rw [←pow_add,←pow_mul];congr 1;ring
  have le := Int.natAbs_sub_le ((((coord x).1:ℤ)*(coord y).2)^4) ((((coord y).1:ℤ)*(coord x).2)^4)
  simp only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at le
  have hr := (depth_pos x).trans_le hx
  have two : 2≤B^r := (show 2≤B by dsimp [B];omega).trans (by simpa only [pow_one] using Nat.pow_le_pow_right (show 0<B by dsimp [B];omega) hr)
  change (determinant x y).natAbs≤B^(9*r)
  calc _≤((coord x).1*(coord y).2)^4+((coord y).1*(coord x).2)^4 := le
       _≤B^(8*r)+B^(8*r) := Nat.add_le_add (bound a.1 b.2) (bound b.1 a.2)
       _=B^(8*r)*2 := by omega
       _≤B^(8*r)*B^r := Nat.mul_le_mul_left _ two
       _=_ := by rw [←pow_add];congr 1;omega

theorem effective_image {p H : ℕ} [prime : Fact p.Prime] (odd : p%2=1) (hh : 2≤H)
    (fit : H≤middle p) (cut : majorant H<p) : (images p H).card=ideal p H := by
  rw [image_card odd hh fit,←marks_count p H hh]
  apply card_image_of_injOn
  intro x hx y hy eq
  by_contra ne
  have hp : 3<p := by have := double_middle odd;omega
  have dx := depth_le hh hx
  have dy := depth_le hh hy
  have pos := Int.natAbs_pos.mpr (unforced odd hp hx hy ne eq)
  exact (not_le_of_gt cut) ((Nat.le_of_dvd pos (prime_divides odd hp (dx.trans fit) (dy.trans fit) eq)).trans (determinant_bound dx dy))

#print axioms determinant_bound
#print axioms effective_image
end
end Erdos478.CentralWindows
