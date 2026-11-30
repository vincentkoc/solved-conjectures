import Green39FixedTemplateMeans

/-! # Fixed-template covering probability under the uniform slice law -/

open Finset Real Green39FixedTemplateMeans Green39BurntgogiSlice Green39CatalogueTails
open Green39IndependentSliceProbability Green39SliceExtensions
open scoped Classical Pointwise

namespace Green39FixedTemplateTails

variable {G : Type*} [Fintype G] [AddCommGroup G]

private theorem lost (U V B : Finset G) :
    (U+B)ᶜ.card ≤ (V+B)ᶜ.card+(V\U).card*B.card := by
  have sub : (U+B)ᶜ ⊆ (V+B)ᶜ ∪ ((V\U)+B) := by
    intro x hx
    by_cases hit : x∈V+B
    · obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hit
      apply mem_union_right
      exact mem_add.mpr ⟨a,mem_sdiff.mpr ⟨ha,fun h => mem_compl.mp hx (mem_add.mpr ⟨a,h,b,hb,rfl⟩)⟩,b,hb,rfl⟩
    · exact mem_union_left _ (mem_compl.mpr hit)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_add_le ..) _))

private theorem exchange (B : Finset G) (k : ℕ) :
    ExchangeLipschitz univ k (Green39FixedTemplateMeans.holes B) B.card := by
  intro A hA V hV one
  have size := (mem_powersetCard.mp hA).2.trans (mem_powersetCard.mp hV).2.symm
  have other := (card_sdiff_le_card_sdiff_iff.mpr size.symm.le).trans one
  have f := (lost A V B).trans (Nat.add_le_add_left (Nat.mul_le_mul_right B.card other) _)
  have g := (lost V A B).trans (Nat.add_le_add_left (Nat.mul_le_mul_right B.card one) _)
  simp only [one_mul] at f g
  have fr : ((A+B)ᶜ.card:ℝ) ≤ (V+B)ᶜ.card + (B.card:ℝ) := by exact_mod_cast f
  have gr : ((V+B)ᶜ.card:ℝ) ≤ (A+B)ᶜ.card + (B.card:ℝ) := by exact_mod_cast g
  unfold Green39FixedTemplateMeans.holes
  exact abs_le.mpr ⟨by linarith only [gr],by linarith only [fr]⟩

noncomputable def floor (N k m : ℕ) : ℝ := N*exp (-(k*m:ℝ)/(N-k-m))

theorem cover_tail {m k : ℕ} (B : Finset G) (size : B.card≤ m)
    (room : k+m<Fintype.card G) :
    chance (fun A => A+B=univ) k ≤
      exp (-(floor (Fintype.card G) k m)^2/(2*(k:ℝ)*(m:ℝ)^2)) := by
  classical
  let N := Fintype.card G
  let f := Green39FixedTemplateMeans.holes B
  have sz : (B.card:ℝ) ≤ m := by exact_mod_cast size
  have rm : (k:ℝ)+m<N := by exact_mod_cast room
  have den : 0<(N:ℝ)-k-m := by linarith
  have loc : k+B.card<Fintype.card G := by omega
  have mean : floor N k m ≤ sliceMean univ k f := by
    apply le_trans _ (mean_bound B loc)
    unfold floor
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    rw [neg_div,neg_div,neg_le_neg_iff]
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sz (by positivity)) (by dsimp [N] at den;linarith)) ?_
    exact div_le_div_of_nonneg_left (by positivity) den (by dsimp [N];linarith)
  have lips : ExchangeLipschitz univ k f m := fun A ha V hv one => (exchange B k A ha V hv one).trans sz
  have fp : 0≤floor N k m := by unfold floor;positivity
  have tail := sliceProbability_le_le (s:=(univ : Finset G)) (k:=k) (by simp only [card_univ];omega)
    lips (by positivity) fp
  have sub : good (fun A => A+B=univ) k ⊆ good (fun A => floor N k m ≤ sliceMean univ k f-f A) k := by
    intro A h
    obtain ⟨ac,all⟩ := mem_good.mp h
    apply mem_good.mpr ⟨ac,?_⟩
    have zero : f A=0 := by simp [f,Green39FixedTemplateMeans.holes,all]
    simpa only [zero,sub_zero] using mean
  have cmp : chance (fun A => A+B=univ) k ≤ chance (fun A => floor N k m ≤ sliceMean univ k f-f A) k := by
    unfold chance
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast card_le_card sub
  apply cmp.trans
  simpa only [sliceProbability,chance,good,card_powersetCard,card_univ] using tail

#print axioms cover_tail

end Green39FixedTemplateTails
