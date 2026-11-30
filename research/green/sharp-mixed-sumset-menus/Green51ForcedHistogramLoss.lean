import Green51PoissonClippedMean
import Green51CompressedTemplateDensities

/-! # Every sample forces a multiplicity-law discrepancy -/

open scoped Pointwise

open Finset Filter Topology Real Green51CrossSumProfiles Green51SlicePoissonHistogram
namespace Green51SharpMixedMenus
open scoped Classical Pointwise

def height (h : ℕ) := 8*2^h

theorem height_cost (h : ℕ) : (height h:ℝ)/(2:ℝ)^(levels h)=share h/8 ∧ 1/(height h:ℝ)=share h/8 := by
  have eq : (2:ℝ)^(levels h)=(2:ℝ)^h*2^h*64 := by rw [levels,show 2*h+6=h+h+6 by omega,pow_add,pow_add];norm_num
  unfold height share
  push_cast
  rw [eq]
  constructor <;> field_simp <;> ring

noncomputable def anchor_threshold (h : ℕ) : ℝ := share h/(4*(height h:ℝ)*((height h:ℝ)+1))

theorem squeezed_histogram (h r : ℕ) (B : Finset (space_group h r)) (sz : B.card=budget h r) :
    ∃ A∈menu h r,anchor_threshold h≤ mixed_distance B A 1 := by
  have subsize : marked h r≤B.card := by rw [sz];exact Nat.le_mul_of_pos_left _ (by positivity : 0<2^h)
  obtain ⟨P,sub,ps⟩ := exists_subset_card_eq subsize
  obtain ⟨A,mem,loss⟩ := compress (m:=marked h r) (l:=levels h) P ps.le
  refine ⟨A,mem,?_⟩
  have asz := template_shape mem
  let N := Fintype.card (space_group h r)
  let J := height h
  have npos : 0<(N:ℝ) := by exact_mod_cast Fintype.card_pos
  have sc : (2:ℝ)^(marked h r+r)/N=1/(2:ℝ)^(levels h) := by
    dsimp [N];rw [parent_card,index_size];push_cast;rw [pow_add,pow_add];field_simp
  have reg : ((budget h r-marked h r:ℕ):ℝ)*A.card/N=1-share h := by
    rw [asz,mul_comm];exact remaining_density h r
  have mean := truncated_bound B A P sub J
  rw [sz,ps] at mean
  have count : ((P+A).card:ℝ)≤(2:ℝ)^(marked h r+r) := by exact_mod_cast loss
  have cut : truncated_mean B A J≤ share h/8+(1-share h) := by
    have scaled := (le_div_iff₀ npos).mpr mean
    rw [add_div,reg,mul_div_assoc] at scaled
    have area := (div_le_div_of_nonneg_right count npos.le).trans_eq sc
    have term := mul_le_mul_of_nonneg_left area (show (0:ℝ)≤J by positivity)
    have equal : (J:ℝ)*(1/(2:ℝ)^levels h)=share h/8 := by rw [mul_one_div];exact (height_cost h).1
    linarith only [scaled,term,equal]
  have jp : 0<J := by dsimp [J,height];positivity
  have low := first_tail jp
  have cmp := comparison B A J
  change _≤_ at low
  rw [(height_cost h).2] at low
  unfold anchor_threshold
  apply (div_le_iff₀ (by dsimp [height];positivity : (0:ℝ)<4*(height h:ℝ)*((height h:ℝ)+1))).mpr
  change share h≤ mixed_distance B A 1*(4*(J:ℝ)*((J:ℝ)+1))
  push_cast at cmp
  nlinarith only [low,cmp,cut,share_positive h]

theorem every_histogram (h r : ℕ) :
    mixed_failures (menu h r) (budget h r) 1 (anchor_threshold h)=univ.powersetCard (budget h r) := by
  ext B
  constructor
  · exact fun bad => (mem_filter.mp bad).1
  · intro hb
    exact mem_filter.mpr ⟨hb,squeezed_histogram h r B (mem_powersetCard.mp hb).2⟩

end Green51SharpMixedMenus

#print axioms Green51SharpMixedMenus.height
#print axioms Green51SharpMixedMenus.height_cost
#print axioms Green51SharpMixedMenus.anchor_threshold
#print axioms Green51SharpMixedMenus.squeezed_histogram
#print axioms Green51SharpMixedMenus.every_histogram
