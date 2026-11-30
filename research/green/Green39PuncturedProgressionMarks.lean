import Green39CyclicMarkCharts
import Green39DeletedSiteMarks
import Green39DirectedGapMarks
import Green39GapConditioning

/-! # An interior deletion gives a two-sided empty-window mark -/

open Finset Green39DeletedSiteMarks Green39DirectedGapMarks Green39CyclicMarkCharts
open Green39GapMarkFootprints Green39GapConditioning
open scoped Classical Pointwise

namespace Green39PuncturedProgressionMarks

theorem footprint {p m t : ℕ} (inside : t < m) (room : m < p) (a : ZMod p) :
    (centres (a+t) (progression 1 m)).erase a = block a 0 (m-1-t) t := by
  let l := m-1-t
  have length : l+t+1=m := by dsimp [l];omega
  have notzero := in_chart a (-(l:ℤ)) t 0 0 l t (by omega) (by omega) (by omega)
    (show (0:ℤ) ∈ Set.Icc (-(l:ℤ)) t from ⟨by omega,by omega⟩)
  have free : a ∉ block a 0 l t := by simpa [vacant] using notzero
  ext y
  constructor
  · intro h
    obtain ⟨ne, member⟩ := mem_erase.mp h
    obtain ⟨j, hj, eq⟩ := mem_image.mp (mem_centres.mp member)
    have jlt := mem_range.mp hj
    simp only [one_mul] at eq
    have val : a+(((t:ℤ)-j : ℤ):ZMod p)=y := by push_cast;linear_combination -eq
    apply mem_image.mpr
    refine ⟨(t:ℤ)-j, ?_, val⟩
    have diff : (t:ℤ)-j ≠ 0 := by
      intro same
      simp only [same, Int.cast_zero, add_zero] at val
      exact ne val.symm
    simp only [vacant, mem_erase, mem_Icc]
    dsimp [l] at *
    omega
  · intro h
    obtain ⟨i, hi, val⟩ := mem_image.mp h
    have rng := mem_Icc.mp (mem_erase.mp hi).2
    let j := ((t:ℤ)-i).toNat
    have ji : (j:ℤ) = t-i := Int.toNat_of_nonneg (by omega)
    have jc := congrArg (fun v : ℤ => (v:ZMod p)) ji
    push_cast at jc
    apply mem_erase.mpr
    refine ⟨fun e => free (e ▸ h), mem_centres.mpr (mem_image.mpr ⟨j,mem_range.mpr (by dsimp [l] at *;omega),?_⟩)⟩
    simp only [one_mul]
    linear_combination jc - val

theorem intact {p : ℕ} [NeZero p] (A : Finset (ZMod p)) (present : A.Nonempty) (m : ℕ) :
    A+progression (1:ZMod p) m ≠ univ ↔ ∃ a, Green39DirectedGapMarks.mark A a 1 m := by
  constructor
  · intro missing
    have fail : A+Green39CyclicGaps.interval p m ≠ univ := by
      simpa only [Green39CyclicGaps.interval, progression, one_mul] using missing
    obtain ⟨a, inside, clear⟩ := Green39CyclicGaps.occupied_gap A present fail
    refine ⟨a,inside,disjoint_left.mpr ?_⟩
    intro y hy hw
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    exact clear j (mem_range.mp hj) (by simpa only [one_mul] using hy)
  · rintro ⟨a,_,clear⟩ full
    have at_end : a+(m:ZMod p) ∈ A+progression 1 m := full ▸ mem_univ _
    obtain ⟨y,hy,t,ht,eq⟩ := mem_add.mp at_end
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have lt := mem_range.mp hj
    apply disjoint_left.mp clear hy
    apply mem_image.mpr
    refine ⟨m-j-1,mem_range.mpr (by omega),?_⟩
    rw [show m-j-1+1=m-j by omega, Nat.cast_sub lt.le, one_mul]
    simp only [one_mul] at eq
    linear_combination -eq

theorem one_hole {p : ℕ} [NeZero p] (A : Finset (ZMod p)) (present : A.Nonempty)
    {m t : ℕ} (inside : t < m) (room : m < p) :
    A+(progression 1 m).erase (t:ZMod p) ≠ univ ↔
      (∃ a, Green39DirectedGapMarks.mark A a 1 m) ∨
      ∃ a, occurs a (block a 0 (m-1-t) t) A := by
  have gaps := intact A present m
  have iso (a : ZMod p) : isolated A (progression 1 m) a t ↔ occurs a (block a 0 (m-1-t) t) A := by
    simp only [isolated, occurs, footprint inside room a]
  constructor
  · intro bad
    obtain ⟨z, out⟩ : ∃ z, z ∉ A+(progression 1 m).erase (t:ZMod p) := by
      by_contra! all
      exact bad (eq_univ_of_forall all)
    rcases erase_fails.mp out with original|one
    · left; apply gaps.mp
      exact fun full => original (full ▸ mem_univ _)
    · exact Or.inr ⟨_, (iso _).mp one⟩
  · rintro (bad | ⟨a, one⟩) full
    · have sub : A+(progression 1 m).erase (t:ZMod p) ⊆ A+progression 1 m :=
        add_subset_add_left (erase_subset ..)
      rw [full, univ_subset_iff] at sub
      exact gaps.mpr bad sub
    · have missing : a+t ∉ A+(progression 1 m).erase (t:ZMod p) :=
        erase_fails.mpr (Or.inr (by simpa using (iso a).mpr one))
      exact missing (full ▸ mem_univ _)

#print axioms footprint
#print axioms intact
#print axioms one_hole

end Green39PuncturedProgressionMarks
