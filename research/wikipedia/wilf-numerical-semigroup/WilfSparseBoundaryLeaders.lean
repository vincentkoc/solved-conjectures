import WilfSparsePrimitiveLeaders

/-! A boundary family with exactly one missing primitive residue class. -/

set_option pp.fullNames true

namespace WilfNumericalSemigroupConjecture.SparseDefect

open AddSubmonoid Finset
open scoped Classical

namespace Boundary

variable {m h : ℕ}

def band (hm : 3 ≤ m) (hh : 2 ≤ h) : Band m where
  pos := by omega
  low := h
  high := h+h
  low_two := hh
  separated := le_rfl
  height := fun i => if i.val=0 then 0 else if i.val=1 then h else h+h
  at_zero := by intro i hi; simp [hi]
  bounds := by intro i hi; simp only [if_neg hi]; split <;> omega

theorem low_residue (hm : 3 ≤ m) (hh : 2 ≤ h) {x : ℕ}
    (hx : x∈(band hm hh).semigroup) (hn : ¬m∣x) (hl : x < m*(h+h)) : x%m=1 := by
  by_contra hn'
  have hmod : x%m≠0 := fun he => hn (Nat.dvd_of_mod_eq_zero he)
  change (if x%m=0 then 0 else if x%m=1 then h else h+h) ≤ x/m at hx
  rw [if_neg hmod,if_neg hn'] at hx
  have hle := (Nat.mul_le_mul_left m hx).trans (Nat.mul_div_le x m)
  omega

theorem leader_lt (hm : 3 ≤ m) (hh : 2 ≤ h) (i : Fin m) :
    (band hm hh).leader i < m*(h+h)+m := by
  let b := band hm hh
  change b.leader i < _
  by_cases hi : i.val=0
  · rw [Band.leader,if_pos hi]
    have hpos := Nat.mul_pos b.pos (show 0 < h+h by omega)
    omega
  · have hle := Nat.mul_le_mul_left m (b.bounds i hi).2
    change m*b.height i ≤ m*(h+h) at hle
    rw [Band.leader,if_neg hi,point]
    have := i.isLt
    omega

theorem primitive_except_two (hm : 3 ≤ m) (hh : 2 ≤ h) (i : Fin m) (h2 : i.val≠2) :
    Primitive (band hm hh).semigroup ((band hm hh).leader i) := by
  let b := band hm hh
  refine ⟨b.leader_pos i,b.leader_mem i,?_⟩
  rintro ⟨a,z,ha,hz,haS,hzS,hsum⟩
  have hminA := b.least_positive ha haS
  have hminZ := b.least_positive hz hzS
  by_cases hi : i.val=0
  · change b.leader i=a+z at hsum
    rw [Band.leader,if_pos hi] at hsum
    omega
  have he : residue b.pos (a+z)=i := hsum ▸ b.leader_residue i
  by_cases hd : m∣a
  · rw [b.residue_add_of_dvd hd] at he
    have := b.minimal_residue hzS hi he
    change b.leader i=a+z at hsum
    omega
  by_cases hd' : m∣z
  · rw [Nat.add_comm,b.residue_add_of_dvd hd'] at he
    have := b.minimal_residue haS hi he
    change b.leader i=a+z at hsum
    omega
  have hlt := leader_lt hm hh i
  have hA := low_residue hm hh haS hd (by omega)
  have hZ := low_residue hm hh hzS hd' (by omega)
  have hf : (a+z)%m=i.val := congrArg Fin.val he
  rw [Nat.add_mod,hA,hZ] at hf
  have h : (1+1)%m=2 := Nat.mod_eq_of_lt (by omega)
  omega

theorem two_decomposes (hm : 3 ≤ m) (hh : 2 ≤ h) :
    ¬Primitive (band hm hh).semigroup ((band hm hh).leader ⟨2,by omega⟩) := by
  let b := band hm hh
  let i : Fin m := ⟨1,by omega⟩
  let j : Fin m := ⟨2,by omega⟩
  change ¬Primitive b.semigroup (b.leader j)
  intro hp
  apply hp.2.2
  refine ⟨b.leader i,b.leader i,b.leader_pos i,b.leader_pos i,b.leader_mem i,b.leader_mem i,?_⟩
  change (if 2=0 then m else point m (if 2=0 then 0 else if 2=1 then h else h+h) 2)=
    (if 1=0 then m else point m (if 1=0 then 0 else if 1=1 then h else h+h) 1)+
    (if 1=0 then m else point m (if 1=0 then 0 else if 1=1 then h else h+h) 1)
  norm_num [point]
  ring

theorem dimension (hm : 3 ≤ m) (hh : 2 ≤ h) : embeddingDim (band hm hh).semigroup=m-1 := by
  let b := band hm hh
  let j : Fin m := ⟨2,by omega⟩
  have he : {x : ℕ | Primitive b.semigroup x}=↑((univ.erase j).image b.leader) := by
    ext x
    constructor
    · intro hx
      have h := b.primitive_is_leader hx
      apply mem_image.mpr
      refine ⟨residue b.pos x,mem_erase.mpr ⟨?_,mem_univ _⟩,h.symm⟩
      intro hj
      rw [hj] at h
      exact two_decomposes hm hh (h ▸ hx)
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact primitive_except_two hm hh i (fun hh' => (mem_erase.mp hi).1 (Fin.ext hh'))
  change {x : ℕ | Primitive b.semigroup x}.ncard=m-1
  rw [he,Set.ncard_coe_finset,card_image_of_injective _ b.leader_injective,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin]

#print axioms WilfNumericalSemigroupConjecture.SparseDefect.Boundary.dimension

end Boundary
end WilfNumericalSemigroupConjecture.SparseDefect
