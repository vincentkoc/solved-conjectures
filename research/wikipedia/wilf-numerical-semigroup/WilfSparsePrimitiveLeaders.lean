import WilfSparseThresholdBand

/-! The minimal generators of a band semigroup consist of the multiplicity and one leader per nonzero residue. -/

set_option pp.fullNames true

namespace WilfNumericalSemigroupConjecture.SparseDefect

open Finset AddSubmonoid
open scoped Classical

def Primitive (S : AddSubmonoid ℕ) (x : ℕ) := 0 < x ∧ x∈S ∧
  ¬ ∃ a b : ℕ,0 < a ∧ 0 < b ∧ a∈S ∧ b∈S ∧ x=a+b

namespace Band

variable {m : ℕ} (b : Band m)

def leader (i : Fin m) := if i.val=0 then m else point m (b.height i) i.val

theorem leader_residue (i : Fin m) : residue b.pos (b.leader i)=i := by
  by_cases hi : i.val=0
  · apply Fin.ext
    simp [leader,residue,hi]
  · simp [leader,hi,point_residue b.pos]

theorem leader_injective : Function.Injective b.leader := by
  intro i j h
  simpa only [leader_residue] using congrArg (residue b.pos) h

theorem leader_mem (i : Fin m) : b.leader i∈b.semigroup := by
  by_cases hi : i.val=0
  · simpa [leader,hi] using b.m_mem
  · simpa [leader,hi] using (b.point_mem (b.height i) i).mpr le_rfl

theorem leader_pos (i : Fin m) : 0 < b.leader i := by
  by_cases hi : i.val=0
  · simpa [leader,hi] using b.pos
  · simp only [leader,if_neg hi,point]
    omega

theorem minimal_residue {x : ℕ} (hx : x∈b.semigroup) {i : Fin m} (hi : i.val≠0)
    (he : residue b.pos x=i) : b.leader i ≤ x := by
  have h : b.height i ≤ x/m := he ▸ (show b.height (residue b.pos x) ≤ x/m from hx)
  have hle := Nat.add_le_add_right (Nat.mul_le_mul_left m h) i.val
  have hp : point m (x/m) i.val=x := he ▸ split_point b.pos x
  rw [leader,if_neg hi]
  exact hle.trans_eq hp

theorem residue_add_of_dvd {a z : ℕ} (ha : m∣a) : residue b.pos (a+z)=residue b.pos z := by
  apply Fin.ext
  simp [residue,Nat.add_mod,Nat.mod_eq_zero_of_dvd ha]

theorem leader_primitive (hstrict : b.high+1 ≤ b.low+b.low) (i : Fin m) : Primitive b.semigroup (b.leader i) := by
  refine ⟨b.leader_pos i,b.leader_mem i,?_⟩
  rintro ⟨a,z,ha,hz,haS,hzS,hsum⟩
  by_cases hi : i.val=0
  · have hmin := b.least_positive ha haS
    rw [leader,if_pos hi] at hsum
    omega
  have he : residue b.pos (a+z)=i := hsum ▸ b.leader_residue i
  by_cases hd : m∣a
  · rw [b.residue_add_of_dvd hd] at he
    have hle := b.minimal_residue hzS hi he
    omega
  by_cases hd' : m∣z
  · rw [Nat.add_comm,b.residue_add_of_dvd hd'] at he
    have hle := b.minimal_residue haS hi he
    omega
  have hle := Nat.add_le_add (b.large_nonmultiple haS hd) (b.large_nonmultiple hzS hd')
  have hw := Nat.mul_le_mul_left m hstrict
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at hw
  have hh := Nat.mul_le_mul_left m (b.bounds i hi).2
  rw [leader,if_neg hi,point] at hsum
  have := i.isLt
  omega

theorem primitive_is_leader {x : ℕ} (hx : Primitive b.semigroup x) :
    x=b.leader (residue b.pos x) := by
  obtain ⟨hp,hm,hnd⟩ := hx
  let i := residue b.pos x
  by_cases hi : i.val=0
  · have hdiv : m∣x := Nat.dvd_of_mod_eq_zero hi
    obtain ⟨k,hk⟩ := hdiv
    change x=b.leader i
    rw [leader,if_pos hi]
    by_contra hne
    have hk1 : 1 < k := by
      by_contra! h
      interval_cases k <;> simp_all
    have hh : k=(k-1)+1 := by omega
    exact hnd ⟨m,m*(k-1),b.pos,Nat.mul_pos b.pos (by omega),b.m_mem,multiple_mem b.m_mem _,
      by calc x=m*((k-1)+1) := hk.trans (congrArg (m*·) hh)
              _ = _ := by ring⟩
  · have hl : b.height i ≤ x/m := hm
    have hxrep : point m (x/m) i.val=x := split_point b.pos x
    change x=b.leader i
    by_contra hne
    have hstrict : b.height i < x/m := by
      refine lt_of_le_of_ne hl ?_
      intro he
      exact hne (by rw [leader,if_neg hi,he,hxrep])
    let k := x/m-b.height i
    have hk : b.height i+k=x/m := by dsimp [k]; omega
    have hh : x=b.leader i+m*k := by
      rw [leader,if_neg hi,← hxrep]
      change m*(x/m)+i.val=(m*b.height i+i.val)+m*k
      rw [← hk]
      ring
    exact hnd ⟨b.leader i,m*k,b.leader_pos i,Nat.mul_pos b.pos (by dsimp [k]; omega),
      b.leader_mem i,multiple_mem b.m_mem _,hh⟩

theorem dimension (hstrict : b.high+1 ≤ b.low+b.low) : embeddingDim b.semigroup=m := by
  have hset : {x : ℕ | Primitive b.semigroup x}=↑(univ.image b.leader) := by
    ext x
    constructor
    · intro hx
      exact mem_image.mpr ⟨residue b.pos x,mem_univ _,(b.primitive_is_leader hx).symm⟩
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact b.leader_primitive hstrict i
  change {x : ℕ | Primitive b.semigroup x}.ncard=m
  rw [hset,Set.ncard_coe_finset,card_image_of_injective _ b.leader_injective,card_univ,Fintype.card_fin]

#print axioms WilfNumericalSemigroupConjecture.SparseDefect.Band.leader_primitive
#print axioms WilfNumericalSemigroupConjecture.SparseDefect.Band.dimension

end Band
end WilfNumericalSemigroupConjecture.SparseDefect
