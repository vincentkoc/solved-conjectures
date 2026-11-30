import Mathlib

/-! # How many sites one finite arithmetic progression contributes to each residue fibre -/

open Finset

namespace Green37PeriodicKakeyaFibres

def line (s d k : ℕ) : Finset ℕ := (range k).image fun j => s+j*d
def fibre (A : Finset ℕ) (L x : ℕ) := A.filter fun y => y%L=x

/-- Every residue compatible modulo d occurs once in the first n terms modulo d*n. -/
theorem phase (d n s x : ℕ) (dp : 0<d) (np : 0<n) (small : x<d*n)
    (compatible : s%d=x%d) : ∃ j<n, (s+j*d)%(d*n)=x := by
  let _ : NeZero n := ⟨np.ne'⟩
  let j := (((x/d:ℕ):ZMod n)-((s/d:ℕ):ZMod n)).val
  have h : (s/d+j) ≡ x/d [MOD n] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_add]
    dsimp [j]
    rw [ZMod.natCast_zmod_val]
    abel
  have e := (h.mul_left' d).add_left (s%d)
  have lhs : s%d+d*(s/d+j)=s+j*d := by rw [Nat.mul_add,←Nat.add_assoc,Nat.mod_add_div,Nat.mul_comm d j]
  have rhs : s%d+d*(x/d)=x := by rw [compatible,Nat.mod_add_div]
  rw [lhs,rhs] at e
  exact ⟨j,ZMod.val_lt _,Eq.trans e (Nat.mod_eq_of_lt small)⟩

/-- Each full period of the progression contributes one point in the prescribed fibre. -/
theorem lower (d n s x k : ℕ) (dp : 0<d) (np : 0<n) (small : x<d*n)
    (compatible : s%d=x%d) :
    k/n  ≤  (fibre (line s d k) (d*n) x).card := by
  obtain ⟨j,hj,eq⟩ := phase d n s x dp np small compatible
  let f := fun i : ℕ => s+(j+i*n)*d
  have inject : Function.Injective f := by
    intro a b h
    change s+(j+a*n)*d=s+(j+b*n)*d at h
    exact Nat.eq_of_mul_eq_mul_right np (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right dp (Nat.add_left_cancel h)))
  have sub : (range (k/n)).image f ⊆ fibre (line s d k) (d*n) x := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have lim := Nat.mul_le_mul_right n (mem_range.mp hi)
    have next : (i+1)*n ≤ k := lim.trans (Nat.div_mul_le_self ..)
    have near : j+i*n<k := by rw [Nat.add_mul,one_mul] at next;omega
    have residue : f i%(d*n)=x := by
      have id : f i=(s+j*d)+i*(d*n) := by dsimp [f];ring
      rw [id,Nat.add_mul_mod_self_right,eq]
    exact mem_filter.mpr ⟨mem_image.mpr ⟨j+i*n,mem_range.mpr near,rfl⟩,residue⟩
  have cap := card_le_card sub
  rwa [card_image_of_injective _ inject,card_range] at cap

theorem complete (d n h s x : ℕ) (dp : 0<d) (np : 0<n) (small : x<d*n)
    (compatible : s%d=x%d) :
    h*d  ≤  (fibre (line s d (h*(d*n))) (d*n) x).card := by
  have q := lower d n s x (h*(d*n)) dp np small compatible
  simpa only [←Nat.mul_assoc,Nat.mul_div_cancel _ np] using q

#print axioms phase
#print axioms lower
#print axioms complete

end Green37PeriodicKakeyaFibres
