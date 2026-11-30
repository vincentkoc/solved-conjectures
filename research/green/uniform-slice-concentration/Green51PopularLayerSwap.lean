import Green51UniformSliceSpectrum
import Green51SubsetExchangeAverages

/-! # How many popular nonzero sums can appear after inserting one point -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers Green51PopularGraphDimensions Green51UniformSliceSpectrum
namespace Green51UniformSliceConcentration
open scoped Classical Pointwise

theorem layer_mono {n : ℕ} {A B : Finset (Cube n)} (inc : A⊆B) (h : ℕ) :
    (popular A h).erase 0⊆(popular B h).erase 0 := by
  intro a ha
  obtain ⟨nz,hm⟩ := mem_erase.mp ha
  refine mem_erase.mpr ⟨nz,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2.trans (card_le_card ?_)⟩⟩
  intro z hz
  obtain ⟨inA,shift⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨inc inA,inc shift⟩

theorem reps_off_new_sums {n : ℕ} (T : Finset (Cube n)) (x a : Cube n) (nz : a≠0) (off : a+x∉T) :
    representatives (insert x T) a=representatives T a := by
  ext z
  have notself : a+x≠x := by simpa using nz
  have eqv : a+z=x ↔ z=a+x := by
    constructor
    · intro h;rw [←h,←add_assoc,ZModModule.add_self,zero_add]
    · intro h;rw [h,←add_assoc,ZModModule.add_self,zero_add]
  by_cases zx : z=x
  · subst z;simp [representatives,notself,off]
  · by_cases az : z=a+x
    · simp [representatives,zx,az,off,nz]
    · simp [representatives,zx,mt eqv.mp az]

theorem increment {n : ℕ} (T : Finset (Cube n)) (x : Cube n) (h : ℕ) :
    punctured_layer T h≤punctured_layer (insert x T) h ∧
      punctured_layer (insert x T) h≤punctured_layer T h+T.card := by
  let P := (popular T h).erase 0
  let Q := (popular (insert x T) h).erase 0
  have inc : P⊆Q := layer_mono (subset_insert x T) h
  have born : Q\P⊆T.image (fun y => y+x) := by
    intro a ha
    obtain ⟨ok,no⟩ := mem_sdiff.mp ha
    obtain ⟨nz,rich⟩ := mem_erase.mp ok
    have hit : a+x∈T := by
      by_contra fail
      have large := (mem_filter.mp rich).2
      rw [reps_off_new_sums T x a nz fail] at large
      exact no (mem_erase.mpr ⟨nz,mem_filter.mpr ⟨mem_univ _,large⟩⟩)
    exact mem_image.mpr ⟨a+x,hit,by rw [add_assoc,ZModModule.add_self,add_zero]⟩
  have bound := (card_le_card born).trans card_image_le
  rw [card_sdiff_of_subset inc] at bound
  change P.card≤Q.card ∧ Q.card≤P.card+T.card
  exact ⟨card_le_card inc,by omega⟩

theorem swap_popular {n : ℕ} (E : Finset (Cube n)) (s h : ℕ) :
    swap_bound E s (fun A => (punctured_layer A h:ℝ)) (s-1:ℕ) := by
  intro T _ size x _ y _
  have hx := increment T x h
  have hy := increment T y h
  have k : s-1=T.card := by omega
  rw [k,abs_le]
  have p : punctured_layer (insert x T) h≤punctured_layer (insert y T) h+T.card := by omega
  have q : punctured_layer (insert y T) h≤punctured_layer (insert x T) h+T.card := by omega
  constructor
  · linarith only [show (punctured_layer (insert y T) h:ℝ)≤(punctured_layer (insert x T) h:ℝ)+T.card by exact_mod_cast q]
  · linarith only [show (punctured_layer (insert x T) h:ℝ)≤(punctured_layer (insert y T) h:ℝ)+T.card by exact_mod_cast p]

end Green51UniformSliceConcentration

#print axioms Green51UniformSliceConcentration.layer_mono
#print axioms Green51UniformSliceConcentration.reps_off_new_sums
#print axioms Green51UniformSliceConcentration.increment
#print axioms Green51UniformSliceConcentration.swap_popular
