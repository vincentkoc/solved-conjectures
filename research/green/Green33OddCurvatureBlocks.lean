import Green33OddNodeSeparation

/-! At most m+1 near-integral samples per fixed Fourier pattern on a block. -/
namespace Green33PolynomialCurvature
open Finset Polynomial Filter
open scoped Classical Topology

def nearValue (A:ℝ[X]) (T U:ℂ) (δ:ℝ) (b i:ℕ):Prop:=
  ∃ z:ℤ,Real.sqrt (b:ℝ)*‖(z:ℂ)-(Real.sqrt (A.eval ((b:ℝ)+i)):ℂ)*T-U‖≤δ

theorem odd_pattern_blocks (A:ℝ[X]) (m:ℕ) (mp:0<m) (deg:A.natDegree=2*m+1) (lc:0<A.leadingCoeff)
    (T U:ℂ) (ui:IsIntegral ℤ (U-1/2)) (L:ℕ):
    ∃ δ:ℝ,0<δ ∧ ∀ᶠ b:ℕ in atTop,((range L).filter (nearValue A T U δ b)).card≤m+1 := by
  let family:=(range L).powersetCard (m+2)
  have sep (S:Finset ℕ) (hs:S∈family):=
    odd_nodes A m mp deg lc L S (mem_powersetCard.mp hs).2 (fun i hi=>(mem_range.mp ((mem_powersetCard.mp hs).1 hi)).le) T U ui
  let rad (S:Finset ℕ):ℝ:=if hs:S∈family then (sep S hs).choose else 1
  have dp (S:Finset ℕ):0<rad S:=by
    dsimp [rad];split_ifs with hs
    · exact (sep S hs).choose_spec.1
    · norm_num
  obtain ⟨S0,_,least⟩:=exists_min_image (insert ∅ family) rad (insert_nonempty ..)
  have all:∀ᶠ b:ℕ in atTop,∀ S∈family,¬∀ i∈S,nearValue A T U (rad S) b i:=by
    apply (Filter.eventually_all_finset family).mpr
    intro S hs
    simpa only [rad,dif_pos hs,nearValue] using (sep S hs).choose_spec.2
  refine ⟨rad S0,dp _,all.mono fun b ready=>?_⟩
  by_contra! many
  obtain ⟨S,sub,size⟩:=exists_subset_card_eq many
  have hs:S∈family:=mem_powersetCard.mpr ⟨sub.trans (filter_subset ..),size⟩
  apply ready S hs
  intro i hi
  obtain ⟨z,near⟩:=(mem_filter.mp (sub hi)).2
  exact ⟨z,near.trans (least S (mem_insert_of_mem hs))⟩

#print axioms odd_pattern_blocks
end Green33PolynomialCurvature
