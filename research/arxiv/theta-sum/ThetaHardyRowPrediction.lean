import ThetaHardyBoundaryWindow

/-! A common set of labelled rows bounds the symmetric difference with the threshold prediction. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyRowPrediction
open ThetaHardyExtremeCutoff ThetaExtremeHardyLabels ThetaPrimitiveHardyInjection
open ThetaHardyThresholdSandwich ThetaHardyThinPairs ThetaHardyBoundaryScales
open ThetaHardyBoundaryErrors ThetaHardyMovingBudget

def predicted (p H : ℕ) : Finset ℕ :=
  if hp : p.Prime then letI : Fact p.Prime := ⟨hp⟩; (labels H).image (rowIndex p) else ∅

lemma predicted_prime {p : ℕ} [Fact p.Prime] (H : ℕ) :
    predicted p H=(labels H).image (rowIndex p) := by simp [predicted,(Fact.out : p.Prime)]

def disagreement (A B : Finset ℕ) := (A \ B).card+(B \ A).card

lemma shared {A B C : Finset ℕ} (ca : C⊆A) (cb : C⊆B) :
    disagreement A B+2*C.card≤A.card+B.card := by
  have a : A \ B ⊆ A \ C := sdiff_subset_sdiff_right _ cb
  have b : B \ A ⊆ B \ C := sdiff_subset_sdiff_right _ ca
  have u := card_sdiff_add_card_eq_card ca
  have v := card_sdiff_add_card_eq_card cb
  unfold disagreement
  have h := card_le_card a
  have k := card_le_card b
  omega

theorem finite {p H : ℕ} [Fact p.Prime] (odd : p%2=1) (h : 0<H) (s : 2*H≤p.sqrt)
    {y : ℝ} (comp : y≤(p:ℝ)/H) (k : 0<width H) (e : err p H 1<1) (l : 0< inner H (err p H 1)) :
    let L := inner H (err p H 1)
    disagreement (above p y) (predicted p H)+2*(labels L).card ≤
      (above p y).card+(labels H).card+4*H*width H := by
  intro L
  have pp := (Fact.out : p.Prime).pos
  have q := Nat.mul_self_le_mul_self s
  have z := Nat.sqrt_le p
  have H2 : 2*H^2<p := by nlinarith only [q,z,Nat.mul_pos h h]
  have Hp : H<p := (show H≤p.sqrt by omega).trans_lt (Nat.sqrt_lt_self (Fact.out : p.Prime).one_lt)
  have c : 0<allowance (1*H) (width H) := by unfold allowance;positivity
  obtain ⟨le,gap,_⟩ := gaps pp h c e l
  change L≤H at le
  change (p:ℝ)/H+allowance (1*H) (width H)<(p:ℝ)/L at gap
  rw [one_mul] at gap
  have al : allowance L (width H)≤allowance H (width H) := by unfold allowance;gcongr
  let J := labels L \ thin L (width H)
  have incl : J⊆labels H := fun _ u => ThetaPrimitiveLayerMass.nested le (mem_sdiff.mp u).1
  have ca : J.image (rowIndex p)⊆above p y :=
    ThetaHardyTrimmedWindow.inside odd k (le.trans_lt Hp) ((add_le_add comp al).trans_lt gap)
  have cb := image_subset_image (f:=rowIndex p) incl
  have u := shared ca cb
  have inj := injective_of_small Hp H2
  rw [card_image_of_injOn (inj.mono incl),card_image_of_injOn inj] at u
  have sub : thin L (width H)⊆labels L := filter_subset ..
  have dec : J.card+(thin L (width H)).card=(labels L).card := card_sdiff_add_card_eq_card sub
  have th := (size L (width H)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 le))
  rw [predicted_prime]
  nlinarith only [u,dec,th]

/-- Any numerical row selection can change in count by at most the number of disagreements. -/
theorem selection (A B : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] :
    |((A.filter f).card:ℝ)-(B.filter f).card|≤disagreement A B := by
  let C := A∩B
  have ca : C.filter f⊆A.filter f := filter_subset_filter _ inter_subset_left
  have cb : C.filter f⊆B.filter f := filter_subset_filter _ inter_subset_right
  have a : A.filter f \ C.filter f ⊆ A \ B := by
    intro h hh
    obtain ⟨x,n⟩ := mem_sdiff.mp hh
    exact mem_sdiff.mpr ⟨(mem_filter.mp x).1,fun y => n (mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp x).1,y⟩,(mem_filter.mp x).2⟩)⟩
  have b : B.filter f \ C.filter f ⊆ B \ A := by
    intro h hh
    obtain ⟨x,n⟩ := mem_sdiff.mp hh
    exact mem_sdiff.mpr ⟨(mem_filter.mp x).1,fun y => n (mem_filter.mpr ⟨mem_inter.mpr ⟨y,(mem_filter.mp x).1⟩,(mem_filter.mp x).2⟩)⟩
  have q := card_sdiff_add_card_eq_card ca
  have r := card_sdiff_add_card_eq_card cb
  have u := card_le_card a
  have v := card_le_card b
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact_mod_cast (show (B.filter f).card≤(A.filter f).card+disagreement A B by unfold disagreement;omega)
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show (A.filter f).card≤disagreement A B+(B.filter f).card by unfold disagreement;omega)

#print axioms finite
#print axioms selection
end Arxiv.«2501.03234».ThetaHardyRowPrediction
