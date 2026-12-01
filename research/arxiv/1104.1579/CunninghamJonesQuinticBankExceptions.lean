import CunninghamJonesQuinticPrimeParameters

/-! Lacunarity makes the total width of square-root windows meeting
an exceptional quintic at most twice their largest possible width. -/
namespace CunninghamChain.QuinticBanks
open Finset JonesFactorCounting JonesRootLifts QuinticRunge
open scoped Classical
noncomputable section

def nearRoot (t : ℕ) := ∃ k≤t.sqrt,hasRoot (t+2*k) 5

theorem doubling_sum (w : ℕ → ℕ) (S : Finset ℕ)
    (sep : ∀ a∈S,∀ b∈S,a<b → 2*w a≤w b) {M : ℕ} (bound : ∀ a∈S,w a≤M) :
    ∑ a∈S,w a≤2*M := by
  induction S using Finset.induction_on_max generalizing M with
  | empty => simp
  | insert a S above ih =>
    have out : a∉S := fun h => (above a h).false
    have old := ih (fun i hi j hj => sep i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
      (M:=w a/2) (fun i hi => by
        have h := sep i (mem_insert_of_mem hi) a (mem_insert_self ..) (above i hi)
        omega)
    rw [sum_insert out]
    have h := bound a (mem_insert_self ..)
    omega

theorem root_width_doubles {a b : ℕ} (gap : 5*(a+1)<b) :
    2*(a.sqrt+1)≤b.sqrt+1 := by
  have root := Nat.sqrt_le a
  have sq : (2*a.sqrt+1)^2≤b := by
    have h : (0:ℤ)≤((a.sqrt:ℤ)-2)^2 := sq_nonneg _
    zify at root gap ⊢
    nlinarith only [root,gap,h]
  have h := Nat.le_sqrt'.mpr sq
  omega

theorem near_count (N : ℕ) : ((oddParameters N).filter nearRoot).card≤2*((3*N).sqrt+1) := by
  let S := (oddParameters (3*N)).filter (fun r => hasRoot r 5)
  let V (r : ℕ) := (range (r.sqrt+1)).image (fun k => r-2*k)
  have cover : (oddParameters N).filter nearRoot⊆S.biUnion V := by
    intro t ht
    obtain ⟨early,k,small,root⟩ := mem_filter.mp ht
    obtain ⟨lo,ge,odd⟩ := mem_filter.mp early
    let r := t+2*k
    have inc : t≤r := by dsimp [r];omega
    have nr : r≤3*N := by have := Nat.sqrt_le_self t;have := mem_range.mp lo;dsimp [r];omega
    have rs : r∈S := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,
      odd.add_even (even_two.mul_right k)⟩,root⟩
    exact mem_biUnion.mpr ⟨r,rs,mem_image.mpr ⟨k,mem_range.mpr (by have := Nat.sqrt_le_sqrt inc;omega),
      by dsimp [r];omega⟩⟩
  have independent {a b : ℕ} (ha : a∈S) (hb : b∈S) (lt : a<b) : 2*(a.sqrt+1)≤b.sqrt+1 := by
    obtain ⟨ea,ra⟩ := mem_filter.mp ha
    obtain ⟨eb,rb⟩ := mem_filter.mp hb
    obtain ⟨_,ga,oa⟩ := mem_filter.mp ea
    obtain ⟨_,_,ob⟩ := mem_filter.mp eb
    exact root_width_doubles (parameter_separation ga oa ob lt (by decide) ra rb)
  calc
    _ ≤ (S.biUnion V).card := card_le_card cover
    _ ≤ ∑ r∈S,(V r).card := card_biUnion_le
    _ ≤ ∑ r∈S,(r.sqrt+1) := sum_le_sum fun r _ => card_image_le.trans_eq (card_range _)
    _ ≤ _ := doubling_sum _ S (fun _ ha _ hb => independent ha hb) (fun r hr => by
      have h := mem_range.mp (mem_filter.mp (mem_filter.mp hr).1).1
      exact Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) _)

#print axioms root_width_doubles
#print axioms near_count
end
end CunninghamChain.QuinticBanks
