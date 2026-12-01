import SubprimeTwoRunNumerator

/-! Ordered intervals covering dyadic averaging parameters and reciprocals of odd node divisors. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

structure Atom where
  lo : Fraction
  hi : Fraction
  tag : ℕ
deriving Inhabited, Repr

def pointAtom (x : Fraction) (n : ℕ) : Atom := ⟨x,x,n⟩

def runAtoms : Array Atom := #[
  pointAtom ⟨-1,2⟩ 1,
  pointAtom ⟨-1,8⟩ 3,
  pointAtom ⟨-1,32⟩ 5,
  pointAtom ⟨-1,128⟩ 7,
  pointAtom ⟨-1,512⟩ 9,
  ⟨⟨-1,2048⟩,⟨1,1024⟩,0⟩,
  pointAtom ⟨1,256⟩ 8,
  pointAtom ⟨1,64⟩ 6,
  pointAtom ⟨1,16⟩ 4,
  pointAtom ⟨1,4⟩ 2]

def divisorAtoms : Array Atom := #[
  ⟨⟨0,1⟩,⟨1,128⟩,0⟩,
  pointAtom ⟨1,127⟩ 127,
  pointAtom ⟨1,113⟩ 113,
  pointAtom ⟨1,109⟩ 109,
  pointAtom ⟨1,107⟩ 107,
  pointAtom ⟨1,103⟩ 103,
  pointAtom ⟨1,101⟩ 101,
  pointAtom ⟨1,97⟩ 97,
  pointAtom ⟨1,89⟩ 89,
  pointAtom ⟨1,83⟩ 83,
  pointAtom ⟨1,79⟩ 79,
  pointAtom ⟨1,73⟩ 73,
  pointAtom ⟨1,71⟩ 71,
  pointAtom ⟨1,67⟩ 67,
  pointAtom ⟨1,61⟩ 61,
  pointAtom ⟨1,59⟩ 59,
  pointAtom ⟨1,53⟩ 53,
  pointAtom ⟨1,47⟩ 47,
  pointAtom ⟨1,43⟩ 43,
  pointAtom ⟨1,41⟩ 41,
  pointAtom ⟨1,37⟩ 37,
  pointAtom ⟨1,31⟩ 31,
  pointAtom ⟨1,29⟩ 29,
  pointAtom ⟨1,23⟩ 23,
  pointAtom ⟨1,19⟩ 19,
  pointAtom ⟨1,17⟩ 17,
  pointAtom ⟨1,13⟩ 13,
  pointAtom ⟨1,11⟩ 11,
  pointAtom ⟨1,7⟩ 7,
  pointAtom ⟨1,5⟩ 5,
  pointAtom ⟨1,3⟩ 3,
  pointAtom ⟨1,1⟩ 1]

def Represents (a : Atom) (n cutoff : ℕ) (x : ℚ) : Prop :=
  ((a.tag = 0 ∧ cutoff ≤ n) ∨ a.tag = n) ∧ a.lo.value ≤ x ∧ x ≤ a.hi.value

instance (a : Atom) (n cutoff : ℕ) (x : ℚ) : Decidable (Represents a n cutoff x) := by
  unfold Represents
  infer_instance

theorem run_covered (n : ℕ) (hn : 1 ≤ n) :
    ∃ i : Fin runAtoms.size, Represents runAtoms[i] n 10 ((-1/2:ℚ)^n) := by
  by_cases h : n ≤ 10
  · interval_cases n <;> decide +kernel
  refine ⟨⟨5,by decide⟩, ?_⟩
  have hb : |(-1/2:ℚ)^n| ≤ (1/2:ℚ)^11 := by
    rw [abs_pow, show |(-1/2:ℚ)| = (1/2:ℚ) by norm_num]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hc : |(-1/2:ℚ)^n| ≤ (1/2048:ℚ) := by norm_num at hb ⊢; exact hb
  obtain ⟨hl,hu⟩ := abs_le.mp hc
  change ((0=0 ∧ 10≤n) ∨ 0=n) ∧ (-1:ℚ)/2048 ≤ _ ∧ _ ≤ 1/1024
  exact ⟨Or.inl ⟨rfl,by omega⟩,by linarith only [hl],by linarith only [hu]⟩

theorem divisor_covered (p : ℕ) (hp : p=1 ∨ p.Prime ∧ p≠2) :
    ∃ i : Fin divisorAtoms.size, Represents divisorAtoms[i] p 128 (1/(p:ℚ)) := by
  by_cases h : p ≤ 127
  · revert hp
    interval_cases p <;> decide +kernel
  refine ⟨⟨0,by decide⟩,?_⟩
  change ((0=0 ∧ 128≤p) ∨ 0=p) ∧ (0:ℚ)/1 ≤ 1/p ∧ 1/(p:ℚ) ≤ 1/128
  have hp' : (128:ℚ) ≤ p := by exact_mod_cast (show 128 ≤ p by omega)
  exact ⟨Or.inl ⟨rfl,by omega⟩,by simp,one_div_le_one_div_of_le (by norm_num) hp'⟩

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.run_covered
#print axioms Arxiv.«1207.5099».TwoRun.divisor_covered
