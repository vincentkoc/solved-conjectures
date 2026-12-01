import Erdos44ShortDifferencePruning

/-! Separate the three types of unordered sums in a union of an old set
and a translated block. A single deleted old/new-block endpoint for each
solution of a+x=T+y+z prevents the only collision left to repair. -/

open Finset Erdos44ShortDifferencePruning

namespace Erdos44TranslatedBlockCollisions

def shift (T : ℕ) (U : Finset ℕ) : Finset ℕ := U.image (fun x => T+x)

def offenders (A S : Finset ℕ) (T : ℕ) : Finset ℕ :=
  S.filter (fun x => ∃ a∈A, ∃ y∈S, ∃ z∈S, a+x=T+y+z)

def keep (A S : Finset ℕ) (T : ℕ) := S\(badEnds A S ∪ offenders A S T)

theorem card_keep (A S : Finset ℕ) (T : ℕ) (sid : IsSidon (S:Set ℕ)) :
    S.card ≤ (keep A S T).card + A.card^2 + (offenders A S T).card := by
  have h := card_le_card (show S ⊆ keep A S T ∪ (badEnds A S ∪ offenders A S T) by
    intro x hx; by_cases e : x∈badEnds A S ∪ offenders A S T
    · exact mem_union_right _ e
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩))
  have one := card_union_le (keep A S T) (badEnds A S ∪ offenders A S T)
  have two := card_union_le (badEnds A S) (offenders A S T)
  have three := count_bad A S sid
  omega

theorem block_sidon {N T : ℕ} {A S : Finset ℕ} (old : ∀ a∈A,a≤N) (gap : 2*N<T)
    (sa : IsSidon (A:Set ℕ)) (ss : IsSidon (S:Set ℕ)) :
    IsSidon (↑(A∪shift T (keep A S T)):Set ℕ) := by
  let U := keep A S T
  have good {x : ℕ} (hx : x∈U) : x∈S\badEnds A S :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h)⟩
  have sub {x : ℕ} (hx : x∈U) : x∈S := (mem_sdiff.mp hx).1
  have no3 {a x y z : ℕ} (ha : a∈A) (hx : x∈U) (hy : y∈U) (hz : z∈U)
      (e : a+x=T+y+z) : False := (mem_sdiff.mp hx).2 (mem_union_right _
        (mem_filter.mpr ⟨sub hx,a,ha,y,sub hy,z,sub hz,e⟩))
  have both {a b x y : ℕ} (ha : a∈A) (hb : b∈A) (hx : x∈U) (hy : y∈U)
      (e : a+(T+x)=b+(T+y)) : a=b ∧ T+x=T+y := by
    obtain ⟨r,s⟩ := mixed_unique A S ha hb (good hx) (good hy) (by omega)
    exact ⟨r,by omega⟩
  have four {i j l r : ℕ} (hi : i∈U) (hj : j∈U) (hl : l∈U) (hr : r∈U)
      (e : T+i+(T+l)=T+j+(T+r)) :
      (T+i=T+j ∧ T+l=T+r) ∨ (T+i=T+r ∧ T+l=T+j) := by
    rcases ss _ (sub hi) _ (sub hj) _ (sub hl) _ (sub hr) (by omega) with ⟨a,b⟩ | ⟨a,b⟩
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩
  intro i hi j hj l hl r hr eq
  change i∈A∪shift T U at hi
  change j∈A∪shift T U at hj
  change l∈A∪shift T U at hl
  change r∈A∪shift T U at hr
  simp only [mem_union,shift,mem_image] at hi hj hl hr
  rcases hi with hi | ⟨x,hx,rfl⟩ <;> rcases hj with hj | ⟨y,hy,rfl⟩ <;>
    rcases hl with hl | ⟨z,hz,rfl⟩ <;> rcases hr with hr | ⟨w,hw,rfl⟩
  all_goals first
    | exact sa _ hi _ hj _ hl _ hr eq
    | exact four hx hy hz hw eq
    | solve | apply Or.inl; exact both hi hj hz hw eq
    | solve | apply Or.inr; exact both hi hr hz hy (by omega)
    | solve | obtain ⟨e,f⟩ := both hl hj hx hw (by omega); exact Or.inr ⟨f,e⟩
    | solve | obtain ⟨e,f⟩ := both hl hr hx hy (by omega); exact Or.inl ⟨f,e⟩
    | solve | exact (no3 hi hz hy hw (by omega)).elim
    | solve | exact (no3 hj hw hx hz (by omega)).elim
    | solve | exact (no3 hl hx hy hw (by omega)).elim
    | solve | exact (no3 hr hy hx hz (by omega)).elim
    | solve | have := old _ hi; have := old _ hl; omega
    | solve | have := old _ hj; have := old _ hr; omega

end Erdos44TranslatedBlockCollisions
