import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-! A reduced rational step visits each point of its denominator grid in one period. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Finset

theorem reduced_grid_sum (r : ℚ) (f : ℝ→ℤ)
    (period : ∀ (x : ℝ) (k : ℤ), f (x+k)=f x) :
    ∑ j∈range r.den,f ((r:ℝ)*j) = ∑ j∈range r.den,f ((j:ℝ)/r.den) := by
  let q := r.den
  let _ : NeZero q := ⟨r.pos.ne'⟩
  let σ (j : ℕ) := ((r.num:ZMod q)*(j:ZMod q)).val
  obtain ⟨a,b,bez⟩ := r.isCoprime_num_den
  have inverse : (a:ZMod q)*(r.num:ZMod q)=1 := by
    have h := congrArg (fun z : ℤ => (z:ZMod q)) bez
    change ((a*r.num+b*(r.den:ℤ):ℤ):ZMod q)=((1:ℤ):ZMod q) at h
    push_cast at h
    have zero : (r.den:ZMod q)=0 := ZMod.natCast_self q
    simpa only [zero,mul_zero,add_zero] using h
  have inj : Set.InjOn σ (range q : Finset ℕ) := by
    intro i hi j hj eq
    have base := ZMod.val_injective q eq
    have cancel := congrArg (fun v : ZMod q => (a:ZMod q)*v) base
    change (a:ZMod q)*(r.num*i)=a*(r.num*j) at cancel
    simp only [←mul_assoc,inverse,one_mul] at cancel
    have hv := congrArg ZMod.val cancel
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),ZMod.val_natCast_of_lt (mem_range.mp hj)] using hv
  have image_eq : (range q).image σ=range q := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (ZMod.val_lt _)
    · exact (card_image_of_injOn inj).ge
  have congr (j : ℕ) : f ((r:ℝ)*j)=f ((σ j:ℝ)/q) := by
    have rem : ((σ j:ℤ):ZMod q)=((r.num*j:ℤ):ZMod q) := by simp [σ]
    obtain ⟨k,hk⟩ := ((ZMod.intCast_eq_intCast_iff ..).mp rem).dvd
    have lift : (r.num:ℝ)*j=(σ j:ℝ)+(q:ℝ)*k := by
      exact_mod_cast (show r.num*(j:ℤ)=(σ j:ℤ)+(q:ℤ)*k by omega)
    have qne : (q:ℝ)≠0 := by exact_mod_cast r.pos.ne'
    have eq : (r:ℝ)*j=(σ j:ℝ)/q+k := by
      rw [Rat.cast_def]
      change (r.num:ℝ)/q*j=_
      field_simp
      linarith only [lift]
    rw [eq,period]
  change ∑ j∈range q,f ((r:ℝ)*j)=∑ j∈range q,f ((j:ℝ)/q)
  calc _ = ∑ j∈range q,f ((σ j:ℝ)/q) := sum_congr rfl fun j _ => congr j
       _ = ∑ j∈(range q).image σ,f ((j:ℝ)/q) := by rw [sum_image inj]
       _ = _ := by rw [image_eq]

#print axioms reduced_grid_sum
end Arxiv.«2211.10788».PrimeRotation
