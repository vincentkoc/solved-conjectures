import NearSquareTranslatedDensity
import NearSquareGrowingCutoff
import NearSquareOriginal

/-! Intersect large primitive factors with the signed squarefree-composite density. -/
namespace PrimesAndPerfectSquares.PrimitiveFactors
open Finset Filter Real SquarefreeDensity
open scoped Topology

def cleanValue (n : ℕ) : Prop := Squarefree (nearValue n) ∧ ¬ Prime (nearValue n)

instance (n : ℕ) : Decidable (cleanValue n) := inferInstanceAs (Decidable (_ ∧ _))

theorem clean_density : Tendsto (fun N : ℕ => (Nat.count cleanValue N:ℝ)/N) atTop (𝓝 eulerDensity) := by
  classical
  rw [← ordinary_mass]
  apply (squarefree_nonprime_density (d:=1) (by decide) 0).congr
  intro N
  rw [Nat.count_eq_card_filter_range]
  have eq : squarefreeNonprimes 1 0 N = (range N).filter cleanValue := by
    ext n
    simp [squarefreeNonprimes,exactSet,value,cleanValue,nearValue,and_assoc]
  rw [eq]

theorem squarefree_primitive_window (pnt : SplitPNT) {K : ℕ → ℕ} (small : SmallCutoff K)
    (lower : ∀ᶠ N in atTop, N ≤ K N) (D : ℕ) {c : ℝ} (hc : c<eulerDensity-1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ A : ℕ, A ≤ D*N → 2*(A+N) ≤ K N →
      ∃ S : Finset ℕ, S ⊆ range N ∧ c*N < (S.card:ℝ) ∧
        ∃ q : ℕ → ℕ, Set.InjOn q S ∧ ∀ i ∈ S, cleanValue (A+i) ∧ K N < q i ∧
          IsPrimitiveAt (A+i) (q i) ∧ (nearValue (A+i)).factorization (q i) = 1 := by
  classical
  let δ := min (1/4:ℝ) ((eulerDensity-1/2-c)/3)
  have dp : 0<δ := lt_min (by norm_num) (by linarith)
  have dt : δ ≤ 1/4 := min_le_left ..
  have ds : δ ≤ (eulerDensity-1/2-c)/3 := min_le_right ..
  have clean := density_in_windows cleanValue clean_density D (b:=eulerDensity-δ) (by linarith)
  have prim := primitive_window pnt small lower (c:=1/2-δ) (by linarith) (by linarith)
  filter_upwards [clean,prim,eventually_gt_atTop (0:ℕ)] with N hcN hpN np
  intro A bound top
  obtain ⟨T,ts,card,f,inj,good⟩ := hpN A top
  let U := (range N).filter fun i => cleanValue (A+i)
  have counts := hcN A bound
  rw [Nat.count_eq_card_filter_range] at counts
  change _ < (U.card:ℝ) at counts
  have union : (T ∪ U).card ≤ N := (card_le_card (union_subset ts (filter_subset _ _))).trans_eq (card_range _)
  have sumR : ((T ∩ U).card:ℝ)+(T ∪ U).card=T.card+(U.card:ℝ) := by exact_mod_cast card_inter_add_card_union T U
  have ub : ((T ∪ U).card:ℝ)≤N := by exact_mod_cast union
  have z := mul_lt_mul_of_pos_right (show c < (1/2-δ)+(eulerDensity-δ)-1 by linarith) (Nat.cast_pos.mpr np : (0:ℝ)<N)
  refine ⟨T ∩ U,Subset.trans inter_subset_left ts,by linarith only [card,counts,sumR,ub,z],f,
    inj.mono (by intro i hi;exact (mem_inter.mp hi).1),?_⟩
  intro i hi
  obtain ⟨ht,hu⟩ := mem_inter.mp hi
  exact ⟨(mem_filter.mp hu).2,good i ht⟩

#print axioms PrimesAndPerfectSquares.PrimitiveFactors.clean_density
#print axioms PrimesAndPerfectSquares.PrimitiveFactors.squarefree_primitive_window

end PrimesAndPerfectSquares.PrimitiveFactors
