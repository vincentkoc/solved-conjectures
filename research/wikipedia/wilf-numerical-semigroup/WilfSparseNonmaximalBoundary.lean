import WilfSparseBoundaryLeaders
import WilfSparseCumulativeCount

/-! A sharp leading lower bound on the sporadic count below maximal embedding dimension. -/

set_option pp.fullNames true

namespace WilfNumericalSemigroupConjecture.SparseDefect

open AddSubmonoid Finset
open scoped Classical

theorem nonmaximal_lower {m : ℕ} {S : AddSubmonoid ℕ} (hS : IsNumericalSemigroup S)
    (hm : 0 < m) (hmem : m∈S) (he : embeddingDim S < m) :
    3*conductor S ≤ 2*m*sporadicCount S+3*m := by
  by_cases hz : conductor S=0
  · simp [hz]
  let f := conductor S-1
  have hcf : conductor S=f+1 := by dsimp [f]; omega
  let K := f/m
  let s := f%m
  let t := (off S m).card
  have hs : s < m := Nat.mod_lt _ hm
  have hpos : 0 < s := by
    by_contra! hn
    have hs0 : s=0 := by omega
    obtain ⟨k,he⟩ := Nat.dvd_of_mod_eq_zero (show f%m=0 from hs0)
    exact frobenius_gap hS hcf (he ▸ multiple_mem hmem k)
  have hc : conductor S=m*K+s+1 := by
    rw [hcf]
    exact congrArg (·+1) (split_point hm f).symm
  have hn := sporadic_formula hmem hs hc
  change sporadicCount S=K+1+t at hn
  have hbound : K ≤ 2*t+2 := by
    by_contra! h
    let V : Fiber m K s t := ⟨S,hS,hmem,hc,rfl⟩
    have heq : embeddingDim S=m := (Fiber.spectrum hs hpos (show 2*t+3 ≤ K by omega) V).2.1
    omega
  have hK : 3*K ≤ 2*sporadicCount S := by omega
  have hc' : conductor S ≤ m*(K+1) := by rw [hc,Nat.mul_add,Nat.mul_one]; omega
  calc
    _ ≤ 3*(m*(K+1)) := Nat.mul_le_mul_left _ hc'
    _ = m*(3*K)+3*m := by ring
    _ ≤ m*(2*sporadicCount S)+3*m := Nat.add_le_add_right (Nat.mul_le_mul_left _ hK) _
    _ = _ := by ring

namespace Boundary

variable {m h : ℕ}

theorem conductor_eq (hm : 3 ≤ m) (hh : 2 ≤ h) : conductor (band hm hh).semigroup=m*(h+h) := by
  let b := band hm hh
  let i : Fin m := ⟨m-1,by omega⟩
  let k := h+h-1
  have he : point m k i.val+1=m*(h+h) := by
    have hk : h+h=k+1 := by dsimp [k]; omega
    change m*k+(m-1)+1=m*(h+h)
    rw [hk,Nat.mul_add,Nat.mul_one]
    omega
  have hgap : point m k i.val∉b.semigroup := by
    rw [b.point_mem]
    change ¬(if m-1=0 then 0 else if m-1=1 then h else h+h) ≤ k
    rw [if_neg (by omega),if_neg (by omega)]
    dsimp [k]
    omega
  change conductor b.semigroup=m*(h+h)
  apply le_antisymm
  · exact Nat.sInf_le (s:={c : ℕ | ∀ x,c ≤ x → x∈b.semigroup}) (show ∀ x,m*(h+h) ≤ x → x∈b.semigroup from fun _ h => b.accepts_high h)
  · by_contra! hw
    exact hgap (b.numerical.mem_of_conductor_le (by omega))

theorem sporadic_eq (hm : 3 ≤ m) (hh : 2 ≤ h) : sporadicCount (band hm hh).semigroup=3*h := by
  let b := band hm hh
  let s := m-1
  let K := h+h-1
  have hs : s < m := by dsimp [s]; omega
  have hc : conductor b.semigroup=m*K+s+1 := by
    rw [conductor_eq hm hh,show h+h=K+1 by dsimp [K]; omega,Nat.mul_add,Nat.mul_one]
    dsimp [s]
    omega
  let one : Fin m := ⟨1,by omega⟩
  have ht (i : Fin m) : tally b.semigroup b.pos i=if i=one then h else 0 := by
    have hle : i.val ≤ s := by dsimp [s]; have := i.isLt; omega
    have htest : i=one ↔ i.val=1 := Fin.ext_iff
    by_cases hi : i.val=0
    · rw [tally_zero b.pos i hi,if_neg (by rw [htest,hi]; decide)]
    rw [tally_at_nonzero b.numerical b.pos b.m_mem hs hc i hi,b.level_eq]
    change K+(if i.val ≤ s then 1 else 0)-(if i.val=0 then 0 else if i.val=1 then h else h+h)=_
    rw [if_pos hle,if_neg hi]
    dsimp [K]
    by_cases ho : i=one
    · rw [if_pos ho,if_pos (htest.mp ho)]
      omega
    · rw [if_neg ho,if_neg (mt htest.mpr ho)]
      omega
  have hsum := tally_sum b.semigroup b.pos
  simp_rw [ht] at hsum
  simp only [sum_ite_eq',mem_univ,if_true] at hsum
  change sporadicCount b.semigroup=3*h
  rw [sporadic_formula b.m_mem hs hc,← hsum]
  dsimp [K]
  omega

theorem sharp_family (hm : 3 ≤ m) (hh : 2 ≤ h) :
    ∃ S : AddSubmonoid ℕ, IsNumericalSemigroup S ∧ m∈S ∧
      (∀ x,0 < x → x∈S → m ≤ x) ∧ conductor S=2*m*h ∧ embeddingDim S=m-1 ∧
      sporadicCount S=3*h ∧ embeddingDim S*sporadicCount S=conductor S+(m-3)*h := by
  let b := band hm hh
  refine ⟨b.semigroup,b.numerical,b.m_mem,fun _ hx hs => b.least_positive hx hs,?_,dimension hm hh,sporadic_eq hm hh,?_⟩
  · rw [conductor_eq hm hh]; ring
  · rw [dimension hm hh,sporadic_eq hm hh,conductor_eq hm hh]
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
    rw [hk]
    simp only [Nat.add_sub_cancel_left]
    have he : 3+k-1=2+k := by omega
    rw [he]
    ring

#print axioms WilfNumericalSemigroupConjecture.SparseDefect.nonmaximal_lower
#print axioms WilfNumericalSemigroupConjecture.SparseDefect.Boundary.sharp_family

end Boundary
end WilfNumericalSemigroupConjecture.SparseDefect
