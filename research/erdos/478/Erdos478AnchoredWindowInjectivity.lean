import Erdos478StartHeightCertificate

/-! # Injectivity on windows with a rationally represented starting index -/
namespace Erdos478.RationalStarts
open Finset PrimeSpacing
noncomputable section

theorem collision_two_le {p i k : ℕ} (hp : p.Prime) (hit : Collision p i k) : 2≤k := by
  have pos := hit.2.1
  by_contra! low
  obtain rfl : k=1 := by omega
  have z := collision_form_zero hp hit (i:ℤ) 1 (by simp)
  have eq (u : ℤ) : form 1 u (1:ℤ)=u := by simp [form]
  simp only [Nat.cast_one,eq,Int.cast_natCast] at z
  have top := hit.2.2.1
  exact Nat.not_dvd_of_pos_of_lt hit.1 (by omega) ((ZMod.natCast_eq_zero_iff i p).mp z)

theorem anchored_injective {p R s H : ℕ} (hp : p.Prime) (no : ¬SmallLift p R)
    (a : ℤ) {b : ℕ} (hb : 0<b) (lift : (a:ZMod p)=(b:ZMod p)*s)
    (hs : 1≤s) (top : s+H<p) (cost : (a.natAbs+1+b*H)*b*H^2≤R) :
    Set.InjOn (fun x : ℕ => x.factorial%p) (Set.Icc s (s+H)) := by
  have forbid {x y : ℕ} (sx : s≤x) (xy : x<y) (endpt : y≤s+H)
      (eq : x.factorial%p=y.factorial%p) : False := by
    let k := y-x
    let j := x-s
    have yk : x+k=y := by dsimp [k];omega
    have xj : s+j=x := by dsimp [j];omega
    have kn : k≤H := by dsimp [k];omega
    have jh : j≤H := by dsimp [j];omega
    have hit : Collision p x k := ⟨by omega,by dsimp [k];omega,by omega,by simpa only [yk] using eq⟩
    let A : ℤ := a+(b:ℤ)*j
    have ax : (A:ZMod p)=(b:ZMod p)*x := by
      dsimp only [A]
      push_cast
      rw [lift,←mul_add,←Nat.cast_add,xj]
    have bound : A.natAbs≤a.natAbs+b*H := by
      apply (Int.natAbs_add_le ..).trans
      simp only [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left b jh) _
    apply no
    refine ⟨x,k,hit,collision_two_le hp hit,A,b,hb,ax,?_⟩
    apply le_trans _ cost
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.pow_le_pow_left kn 2)
  intro x hx y hy eq
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact forbid hx.1 h hy.2 eq
  · exact forbid hy.1 h hx.2 eq.symm

theorem anchored_image {p R s H : ℕ} (hp : p.Prime) (no : ¬SmallLift p R)
    (a : ℤ) {b : ℕ} (hb : 0<b) (lift : (a:ZMod p)=(b:ZMod p)*s)
    (hs : 1≤s) (top : s+H<p) (cost : (a.natAbs+1+b*H)*b*H^2≤R) :
    ((Icc s (s+H)).image (fun i => i.factorial%p)).card=H+1 := by
  have inj := anchored_injective hp no a hb lift hs top cost
  rw [card_image_iff.mpr (by simpa using inj),Nat.card_Icc]
  omega

#print axioms collision_two_le
#print axioms anchored_injective
#print axioms anchored_image
end
end Erdos478.RationalStarts
