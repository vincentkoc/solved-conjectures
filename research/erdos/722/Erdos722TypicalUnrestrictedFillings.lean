import Erdos722OneTranslationCount

/-! # Quantitative asymmetry for arbitrary independent fillings of all base blocks -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

abbrev pathArray (d : ℕ) (hd : 3≤d) := pathMatching (pathLabels d (by omega))
abbrev system (d : ℕ) (hd : 3≤d) (a : AllFillings d) := fullRule d (pathArray d hd) a

def symmetricFillings (d : ℕ) (hd : 3≤d) := (univ : Finset (AllFillings d)).filter fun a =>
  ∃ e : Perm (Cube d × Fibre), e≠1 ∧ e.finsetCongr.finsetCongr (system d hd a).blocks=(system d hd a).blocks

theorem path_hypotheses (d : ℕ) (hd : 3≤d) : FibreHypotheses (cubeRule d) (pathArray d hd) :=
  ⟨cube_separates _,⟨_,path_star _⟩,path_noFix _⟩

/-- For b(n)=binom(n,3)/4, at most (4^n-1) / 3^{b(n)-b(n/2)} of all
labelled fillings have a nonidentity point automorphism. -/
theorem symmetric_count (d : ℕ) (hd : 3≤d) :
    3^(blockLoss d)*(symmetricFillings d hd).card ≤
      (4^(2^d)-1)*55296^(blockNumber (2^d)) := by
  let M := pathArray d hd
  let shifts := (univ : Finset (Cube d → Fibre)).erase 0
  let F (t : Cube d → Fibre) := (univ : Finset (AllFillings d)).filter (Preserves M t)
  have sub : symmetricFillings d hd ⊆ shifts.biUnion F := by
    intro a ha
    obtain ⟨e,ne,auto⟩ := (mem_filter.mp ha).2
    have large : 7 ≤ (2^d-4)+4 := by
      have lim := Nat.pow_le_pow_right (by decide : 0<2) hd
      omega
    obtain ⟨t,eq⟩ := all_path_isomorphisms (pathLabels d (by omega)) large (full_compatible d M a)
      (full_compatible d M a) (path_hypotheses d hd) auto
    have nz : t≠0 := by
      rintro rfl
      apply ne
      rw [eq]
      apply Equiv.ext
      rintro ⟨i,x⟩
      change (i,move 1 x+0)=(i,x)
      rw [move_one,add_zero]
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨nz,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,by rw [eq] at auto; exact auto⟩⟩
  have each (t) (ht : t∈shifts) : 3^(blockLoss d)*(F t).card ≤ 55296^(blockNumber (2^d)) := by
    have eq : (F t).card=Nat.card {a // Preserves M t a} := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    rw [eq]; exact one_translation M t (mem_erase.mp ht).1
  have le := Nat.mul_le_mul_left (3^(blockLoss d)) ((card_le_card sub).trans card_biUnion_le)
  rw [mul_sum] at le
  have bound := le.trans (sum_le_sum each)
  have size : shifts.card=4^(2^d)-1 := by
    rw [show shifts=(univ : Finset (Cube d → Fibre)).erase 0 from rfl,card_erase_of_mem (mem_univ _),card_univ]
    simp [Cube,Fibre]
  simpa [size] using bound

#print axioms pathArray
#print axioms system
#print axioms symmetricFillings
#print axioms path_hypotheses
#print axioms symmetric_count
end
end Erdos722.PathTransport
