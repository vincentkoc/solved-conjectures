import FormalConjectures.Arxiv.«1104.1579».CunninghamChain
import Mathlib

/-! Prime-power divisibility counts on the two Cunningham prefixes with a common seed. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset

def prefixProduct (k x : ℕ) := ∏ i∈range k, firstKindTerm x i * secondKindTerm x i

def levelHits (m k x : ℕ) :=
  ((range k).filter fun i => m∣firstKindTerm x i).card +
  ((range k).filter fun i => m∣secondKindTerm x i).card

theorem first_mod {m : ℕ} (x i : ℕ) :
    (firstKindTerm x i : ZMod m)=(2:ZMod m)^i*(x+1)-1 := by
  induction i with
  | zero => simp [firstKindTerm]
  | succ i ih => simp only [firstKindTerm,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_one,ih,pow_succ];ring

theorem second_mod {m x : ℕ} (pos : 0<x) (i : ℕ) :
    (secondKindTerm x i : ZMod m)=(2:ZMod m)^i*(x-1)+1 := by
  have hp (j : ℕ) : 0<secondKindTerm x j := by
    induction j with
    | zero => exact pos
    | succ j ih => simp only [secondKindTerm];omega
  induction i with
  | zero => simp [secondKindTerm]
  | succ i ih =>
    have le : 1≤2*secondKindTerm x i := by have := hp i;omega
    simp only [secondKindTerm,Nat.cast_sub le,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,ih,pow_succ]
    ring

theorem level_congr {m x y : ℕ} (xp : 0<x) (yp : 0<y)
    (eq : (x:ZMod m)=y) (k : ℕ) : levelHits m k x=levelHits m k y := by
  unfold levelHits
  congr 1 <;> congr 1 <;> apply filter_congr <;> intro i _
  · simp only [←ZMod.natCast_eq_zero_iff,first_mod,eq]
  · simp only [←ZMod.natCast_eq_zero_iff,second_mod xp,second_mod yp,eq]

theorem level_at_one {m : ℕ} (mp : 1 < m) (k : ℕ) :
    levelHits m k 1=k/orderOf (2:ZMod m) := by
  let : Fact (1 < m) := ⟨mp⟩
  let : NeZero m := ⟨by omega⟩
  have plus (i : ℕ) : m∣firstKindTerm 1 i ↔ orderOf (2:ZMod m)∣i+1 := by
    rw [←ZMod.natCast_eq_zero_iff,first_mod,orderOf_dvd_iff_pow_eq_one,pow_succ,sub_eq_zero]
    norm_num
  have minus (i : ℕ) : ¬m∣secondKindTerm 1 i := by
    rw [←ZMod.natCast_eq_zero_iff,second_mod (by decide : 0<1)];simp
  simpa [levelHits,plus,minus] using Nat.card_multiples k (orderOf (2:ZMod m))

/-- Any fixed phase of period d occurs at least floor(k/d) times. -/
theorem floor_le_hits {d k r : ℕ} (small : r<d) (P : ℕ → Prop) [DecidablePred P]
    (phase : ∀ j, P (j*d+r)) : k/d≤((range k).filter P).card := by
  let I := (range (k/d)).image (fun j => j*d+r)
  have eq : I.card=k/d := by
    rw [show I=(range (k/d)).image (fun j => j*d+r) from rfl,card_image_of_injective,card_range]
    intro a b h
    change a*d+r=b*d+r at h
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0<d) (by omega)
  rw [←eq]
  apply card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have le := Nat.mul_le_mul_right d (Nat.succ_le_of_lt (mem_range.mp hj))
  rw [Nat.succ_mul] at le
  have top := Nat.div_mul_le_self k d
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),phase j⟩

#print axioms level_at_one
#print axioms floor_le_hits
end CunninghamChain.PairedFixedDivisor
