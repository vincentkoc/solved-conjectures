import TaxicabQuinticSperner

/-! Count the distinct positive multiset representations in the original taxicab predicate. -/
namespace Taxicab.FifthPowerFactors
open Finset

def unorderedPair (z : ℕ × ℕ) : Multiset ℕ := {z.1,z.2}

private theorem unordered_inj (x : ℕ) : Set.InjOn unorderedPair (reps x) := by
  intro z hz w hw eq
  have zs := (mem_reps.mp hz).2.1
  have ws := (mem_reps.mp hw).2.1
  have zmem : z.1 ∈ unorderedPair w := eq ▸ (by simp [unorderedPair] : z.1∈unorderedPair z)
  have wmem : w.1 ∈ unorderedPair z := eq.symm ▸ (by simp [unorderedPair] : w.1∈unorderedPair w)
  simp [unorderedPair] at zmem wmem
  have same : z.1=w.1 := by omega
  change z.1 ::ₘ {z.2} = w.1 ::ₘ {w.2} at eq
  rw [same,Multiset.cons_inj_right,Multiset.singleton_inj] at eq
  exact Prod.ext same eq

theorem original_multiplicity (x n : ℕ) : IsTaxicabFor' 5 2 n x ↔ n≤(reps x).card := by
  classical
  let F := (reps x).image unorderedPair
  have size : F.card=(reps x).card := card_image_of_injOn (unordered_inj x)
  constructor
  · rintro ⟨S,bound,all⟩
    have sub : S⊆F := by
      intro L hL
      obtain ⟨card,pos,val⟩ := all L hL
      obtain ⟨a,b,rfl⟩ := Multiset.card_eq_two.mp card
      simp at pos val
      by_cases ab : a≤b
      · exact mem_image.mpr ⟨(a,b),mem_reps.mpr ⟨by change 0<a; omega,ab,val⟩,rfl⟩
      · exact mem_image.mpr ⟨(b,a),mem_reps.mpr ⟨by change 0<b; omega,by omega,by simpa [add_comm] using val⟩,
          Multiset.pair_comm b a⟩
    exact bound.trans ((card_le_card sub).trans_eq size)
  · intro bound
    refine ⟨F,size ▸ bound,?_⟩
    intro L hL
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hL
    obtain ⟨p,ord,val⟩ := mem_reps.mp hz
    have b : 0<z.2 := by omega
    refine ⟨by simp [unorderedPair],by simp [unorderedPair,Ne.symm p.ne',Ne.symm b.ne'],?_⟩
    simpa [unorderedPair] using val

#print axioms Taxicab.FifthPowerFactors.original_multiplicity
end Taxicab.FifthPowerFactors
