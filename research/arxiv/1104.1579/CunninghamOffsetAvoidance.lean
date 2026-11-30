import CunninghamOffsetLongMinimum

/-! Residues that avoid both shifted prefixes, including the nonprimitive primes. -/
namespace CunninghamChain.ShiftedDivisor
open Finset PairedFixedDivisor

def survives {q : ℕ} (h k : ℕ) (a : ZMod q) : Prop :=
  ∀ i<k,(2:ZMod q)^i*(a+h+1)≠1 ∧ (2:ZMod q)^i*(1-a)≠1

theorem survives_iff {q x : ℕ} (pr : q.Prime) (xp : 0<x) (h k : ℕ) :
    survives h k (x:ZMod q) ↔ ¬q∣paired h k x := by
  let : Fact q.Prime := ⟨pr⟩
  have up (i : ℕ) : (firstKindTerm (x+h) i:ZMod q)≠0 ↔ (2:ZMod q)^i*(x+h+1)≠1 := by
    rw [first_mod,Nat.cast_add,sub_ne_zero]
  have down (i : ℕ) : (secondKindTerm x i:ZMod q)≠0 ↔ (2:ZMod q)^i*(1-x)≠1 := by
    rw [second_mod xp]
    constructor <;> intro ne eq <;> apply ne <;> linear_combination -eq
  rw [←ZMod.natCast_eq_zero_iff,paired,Nat.cast_mul]
  change _ ↔ (_ * _ : ZMod q) ≠ 0
  rw [mul_ne_zero_iff]
  simp only [branch,if_true,Bool.false_eq_true,if_false,Nat.cast_prod,prod_ne_zero_iff,mem_range,
    up,down,survives]
  exact ⟨fun h => ⟨fun _ hi => (h _ hi).1,fun _ hi => (h _ hi).2⟩,
    fun ⟨u,v⟩ i hi => ⟨u i hi,v i hi⟩⟩

theorem survives_unit {q k h : ℕ} {a : ZMod q} (kp : 0<k) (ok : survives h k a) : a≠0 := by
  intro eq
  have := (ok 0 kp).2
  simp [eq] at this

theorem realize_survivor {q h k : ℕ} (pr : q.Prime) {a : ZMod q} (nz : a≠0)
    (ok : survives h k a) :
    ∃ x : ℕ, 0<x ∧ x.Coprime q ∧ (paired h k x).factorization q=0 := by
  obtain ⟨x,xp,eq⟩ := positive_rep pr.pos a
  have nd := (ZMod.natCast_eq_zero_iff x q).not.mp (eq ▸ nz)
  refine ⟨x,xp,(pr.coprime_iff_not_dvd.mpr nd).symm,Nat.factorization_eq_zero_of_not_dvd ?_⟩
  exact (survives_iff pr xp h k).mp (eq ▸ ok)

theorem nonprimitive_survivor {q : ℕ} (pr : q.Prime) (odd : 2<q)
    (short : orderOf (2:ZMod q)≠q-1) (h : ℕ) :
    ∃ a : ZMod q, a≠0 ∧ ∀ k,survives h k a := by
  let : Fact q.Prime := ⟨pr⟩
  have bad : q∉ArtinPrimitiveRootsConjecture.S 2 := fun h => short (by simpa using h.2)
  let t := (-(h:ZMod q)).val
  have ht : (t:ZMod q)=-(h:ZMod q) := ZMod.natCast_zmod_val _
  obtain ⟨u,hu⟩ := PairedGaps.local_nonprimitive t q pr odd bad
  have ok (k : ℕ) : survives h k (u-(h:ZMod q)-1) := by
    intro i _
    have both := hu i
    rw [ht] at both
    constructor
    · convert both.1 using 2; ring
    · intro eq
      apply both.2
      linear_combination -eq
  exact ⟨_,survives_unit (by decide : 0<1) (ok 1),ok⟩

#print axioms survives_iff
#print axioms nonprimitive_survivor
end CunninghamChain.ShiftedDivisor
