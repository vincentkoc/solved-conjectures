import Green51GraphPopularityLowerBound
import Green51RectangularFlatTails
import Green51MultiplicityBudgets

/-! # Simultaneous finite bounds for all representation thresholds -/

open scoped Pointwise

open Finset Green53BasisHoles Green51SparseFlatMatchings Green51TypicalGraphDoubles Green51RectangularGraphFlats
namespace Green51PopularGraphDimensions
open scoped Pointwise Classical
local notation "F" => ZMod 2

theorem popular_antitone {n u h : ℕ} (A : Finset (Cube n)) (le : u≤h) : popular A h⊆popular A u := by
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,le.trans (mem_filter.mp hz).2⟩

noncomputable def popular_rank {n x m : ℕ} (E : Cube n≃+Cube x×Cube m) (f : Cube x→Cube m) (h : ℕ) :=
  maxCosetDim F (Cube n) (↑(popular (sample E.toEquiv f) h):Set _)

noncomputable def exceptional {n x m : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) (j : ℕ) :
    Finset (Cube x→Cube m) := univ.filter fun f => ∃ h, 1≤h ∧ h≤2*2^j ∧
      (popular_rank E.toAddEquiv f h<Nat.log 2 n-multiplicity_cost j ∨ block_dim n<popular_rank E.toAddEquiv f h)

theorem finite_sandwich {n x m j : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) (dim : n=x+m) :
    exceptional E j ⊆ low_mass E.toAddEquiv j∪large_flats E := by
  classical
  intro f hf
  by_cases bad : f∈low_mass E.toAddEquiv j
  · exact mem_union_left _ bad
  apply mem_union_right
  obtain ⟨h,hp,hh,fail⟩ := (mem_filter.mp hf).2
  let A := sample E.toAddEquiv.toEquiv f
  have size : 2^n≤2^((j+2)*2^j+3)*(popular A (2*2^j)).card := by
    simp only [low_mass,mem_filter,mem_univ,true_and,not_lt] at bad
    calc
      2^n = 2^x*2^m := by rw [dim,pow_add]
      _ ≤ _ := bad
  have lb := all_dense_lower (popular A (2*2^j)) size
  have lower := maxCosetDim_mono F (Cube n) (A:=(↑(popular A (2*2^j)):Set _)) (B:=(↑(popular A h):Set _)) (popular_antitone A hh)
  have upper := maxCosetDim_mono F (Cube n) (A:=(↑(popular A h):Set _)) (B:=(↑(A+A):Set _)) (popular_subset A hp)
  rcases fail with fail|fail
  · exact False.elim ((not_lt_of_ge (lb.trans lower)) fail)
  · exact mem_filter.mpr ⟨mem_univ _,fail.trans_le upper⟩

theorem low_mass_fraction {n x m j : ℕ} (E : Cube n≃+Cube x×Cube m) (jm : j<x) (mx : m≤x) :
    fraction (low_mass E j)≤8*(2:ℝ)^((j+2)*2^j)/(2:ℝ)^m := by
  let W := Fintype.card (Cube x→Cube m)
  let b := (j+2)*2^j
  have wp : (0:ℝ)<W := by dsimp [W];exact_mod_cast Fintype.card_pos
  have h : (2:ℝ)^m*((low_mass E j).card:ℝ)≤8*(2:ℝ)^b*W := by exact_mod_cast low_mass_count E jm mx
  have eq : (W:ℝ)=(Fintype.card (Cube m):ℝ)^Fintype.card (Cube x) := by dsimp [W];rw [Fintype.card_fun,Nat.cast_pow]
  rw [fraction,←eq]
  apply (div_le_div_iff₀ wp (by positivity)).mpr
  linarith only [h]

theorem simultaneous_tail {n x m j : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) (dim : n=x+m)
    (large : 2^40≤n) (left : m≤x) (right : x≤ m+1) (jm : j<x) :
    fraction (exceptional E j)≤(8*(2:ℝ)^((j+2)*2^j)+1)/(2:ℝ)^m := by
  have count := (card_le_card (finite_sandwich E dim (j:=j))).trans (card_union_le ..)
  have h : fraction (exceptional E j)≤fraction (low_mass E.toAddEquiv j)+fraction (large_flats E) := by
    unfold fraction;rw [←add_div];gcongr;exact_mod_cast count
  have lim := h.trans (add_le_add (low_mass_fraction _ jm left) (global_flat_tail E large (by omega) (by omega) left right))
  simpa only [←one_div,←add_div] using lim

end Green51PopularGraphDimensions

#print axioms Green51PopularGraphDimensions.popular_antitone
#print axioms Green51PopularGraphDimensions.popular_rank
#print axioms Green51PopularGraphDimensions.exceptional
#print axioms Green51PopularGraphDimensions.finite_sandwich
#print axioms Green51PopularGraphDimensions.low_mass_fraction
#print axioms Green51PopularGraphDimensions.simultaneous_tail
