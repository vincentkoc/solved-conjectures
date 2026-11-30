import Green39PrimeAffineThreshold
import Green39SeparatedHolePacking
import Green39BoundedPackingPositive

/-! # Recovering every separated hole from a finite cyclic template -/

open Finset Filter Real Green39BoundedPackingPositive Green39TrimmedHoleComponents
open Green39PackedDeletionRate Green39IndependentSliceProbability Green39DirectedGapMarks
open scoped Classical Topology Pointwise

namespace Green39PackedTemplateEquivalence

def holes {p : ℕ} (m : ℕ) (T : Finset (ZMod p)) : Finset ℕ :=
  (range m).filter fun j : ℕ => (j:ZMod p)∉T

/-- The exponential estimate holds for each finite packing, independently of how it was chosen. -/
theorem packing_test {p k m s : ℕ} [NeZero p] (large : 2 ≤ k) (fit : k≤p) (small : m<p)
    (room : 2*m ≤ p-k) (T : Finset (ZMod p)) (sub : T ⊆ progression 1 m)
    (Q : Finset ℕ) (nonempty : Q.Nonempty) (inside : Q ⊆ holes m T) (sep : separated s Q) :
    chance (fun A : Finset (ZMod p) => A+T=univ) k ≤ exp (-(cost k (p-k) m s)*(Q.card:ℝ)) := by
  let d := Q.card-1
  have pos := card_pos.mpr nonempty
  have hc : Q.card=d+1 := by dsimp [d];omega
  let idx := fun j : ℕ => (⟨min j d,Nat.lt_succ_of_le (min_le_right ..)⟩ : Fin (d+1))
  let b := fun j => Q.orderEmbOfFin hc (idx j)
  have bm (j) : b j∈Q := orderEmbOfFin_mem Q hc _
  have sorted : Monotone b := fun _ _ le => (Q.orderEmbOfFin hc).monotone (min_le_min_right _ le)
  have step (l) (h : l<d) : s≤b (l+1)-b l := by
    have less : idx l < idx (l+1) := by
      change min l d < min (l+1) d
      omega
    have gap := sep _ (bm l) _ (bm (l+1)) ((Q.orderEmbOfFin hc).strictMono less)
    omega
  have f := Green39SeparatedHolePacking.finite large fit small room T b sub sorted
    (mem_range.mp (mem_filter.mp (inside (bm d))).1) (fun l _ => (mem_filter.mp (inside (bm l))).2) step
  simpa only [hc,Nat.cast_add,Nat.cast_one] using f

/-- A finite uniform packing bound required by any given positive cover probability. -/
theorem cardinality {p k m s : ℕ} [NeZero p] (large : 2 ≤ k) (fit : k≤p) (small : m<p)
    (room : 2*m ≤ p-k) (T : Finset (ZMod p)) (sub : T ⊆ progression 1 m)
    {ε r : ℝ} (positive : 0<ε) (rp : 0<r) (intensity : r ≤ cost k (p-k) m s)
    (success : ε ≤ chance (fun A : Finset (ZMod p) => A+T=univ) k) :
    ∀ (Q : Finset ℕ), Q ⊆ holes m T → separated s Q → Q.card ≤ ⌈-log ε/r⌉₊ := by
  intro Q inH sep
  by_cases empty : Q=∅
  · simp [empty]
  have bound := packing_test large fit small room T sub Q (nonempty_iff_ne_empty.mpr empty) inH sep
  have logb := log_le_log positive (success.trans bound)
  rw [log_exp] at logb
  have mult := mul_le_mul_of_nonneg_right intensity (Nat.cast_nonneg Q.card (α:=ℝ))
  have sq : (Q.card:ℝ) ≤ -log ε/r := (le_div_iff₀ rp).mpr (by linarith only [logb,mult])
  exact_mod_cast sq.trans (Nat.le_ceil _)


noncomputable def cap (C : ℝ) (k : ℕ) : ℕ := ⌈(k:ℝ)*(log k+C)⌉₊+2

theorem cap_center (k : ℕ → ℕ) (C : ℝ) (cn : 0 ≤ C) (grow : Tendsto k atTop atTop) :
    Tendsto (fun u => (cap C (k u):ℝ)/k u-log (k u)) atTop (𝓝 C) := by
  have kt : Tendsto (fun u => (k u:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have small := (tendsto_const_nhds (x:=(3:ℝ))).div_atTop kt
  have hi := (tendsto_const_nhds (x:=C)).add small
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  · filter_upwards [kt.eventually_gt_atTop 0] with u pos
    have low := Nat.le_ceil ((k u:ℝ)*(log (k u)+C))
    unfold cap
    push_cast
    apply le_sub_iff_add_le.mpr
    apply (le_div_iff₀ pos).mpr
    linarith only [low]
  · filter_upwards [kt.eventually_gt_atTop 0,(Green39CouponWindowScale.log_top.comp grow).eventually_ge_atTop 0] with u pos lg
    have nn : 0 ≤ (k u:ℝ)*(log (k u)+C) := mul_nonneg pos.le (add_nonneg lg cn)
    have ceil := Nat.ceil_lt_add_one nn
    unfold cap
    push_cast
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ pos).mpr
    have eq : 3/(k u:ℝ)*k u=3 := div_mul_cancel₀ _ pos.ne'
    linarith only [ceil,eq]

/-- In a bounded critical window the success probabilities stay bounded away
from zero exactly when all sufficiently large templates have bounded
square-root-separated hole packings. -/
theorem equivalence (p m : ℕ → ℕ) [∀ u,NeZero (p u)] (T : ∀ u,Finset (ZMod (p u)))
    (grow : Tendsto p atTop atTop) {C : ℝ} (cn : 0 ≤ C)
    (window : ∀ᶠ u in atTop, |(m u:ℝ)/(p u).sqrt-log ((p u).sqrt)|≤C)
    (sub : ∀ᶠ u in atTop, T u ⊆ progression 1 (m u)) :
    (∃ ε : ℝ, 0<ε ∧ ∀ᶠ u in atTop, ε ≤ chance (fun A : Finset (ZMod (p u)) => A+T u=univ) (p u).sqrt) ↔
      ∃ H : ℕ, ∀ᶠ u in atTop, ∀ (Q : Finset ℕ), Q ⊆ holes (m u) (T u) →
        separated (p u).sqrt Q → Q.card ≤ H := by
  let k := fun u => (p u).sqrt
  let M := fun u => cap C (k u)
  have kg := Green39AdaptiveAffineHoles.sqrt_top.comp grow
  have kr : Tendsto (fun u => (k u:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp kg
  have sq : ∀ᶠ u in atTop, (k u)^2≤p u ∧ p u<(k u+1)^2 :=
    Eventually.of_forall fun u => ⟨Nat.sqrt_le' _,Nat.lt_succ_sqrt' _⟩
  have cen := cap_center k C cn kg
  have sz : ∀ᶠ u in atTop, 2 ≤ M u := Eventually.of_forall fun u => by dsimp [M,cap];omega
  have room := (Green39SquareSpacingBudget.cost p k M (fun _ => 0) kg sq
    (sz.mono fun u h => (show 0 < M u by omega)) cen 2).1
  simp only [Nat.add_zero] at room
  have fits : ∀ᶠ u in atTop, m u ≤ M u := by
    filter_upwards [window,kr.eventually_gt_atTop 0] with u hw kp
    have step := (abs_le.mp hw).2
    change (m u:ℝ)/k u-log (k u) ≤ C at step
    have le := (div_le_iff₀ kp).mp (sub_le_iff_le_add.mp step)
    have he := Nat.le_ceil ((k u:ℝ)*(log (k u)+C))
    have bound : (m u:ℝ) ≤ (⌈(k u:ℝ)*(log (k u)+C)⌉₊:ℕ) := by linarith only [le,he]
    have nat : m u ≤ ⌈(k u:ℝ)*(log (k u)+C)⌉₊ := by exact_mod_cast bound
    dsimp [M,cap];omega
  constructor
  · rintro ⟨ε,ep,ok⟩
    let r := (exp (-C)-exp (-(C+1)))/4
    have diff : 0<exp (-C)-exp (-(C+1)) := sub_pos.mpr (exp_lt_exp.mpr (by linarith))
    have rp : 0<r := by dsimp [r];linarith
    have one : Tendsto (fun u => (k u:ℝ)/k u) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [kr.eventually_gt_atTop 0] with u hp
      rw [div_self hp.ne']
    have intensity := cost_limit p k M k kg sq sz cen one
    have strict : r < (exp (-C)-exp (-(C+1)))/2 := by dsimp [r];linarith
    refine ⟨⌈-log ε/r⌉₊,?_⟩
    filter_upwards [ok,sub,fits,room,kg.eventually_ge_atTop 2,intensity.eventually_const_lt strict] with u success inT mf rm large ri
    intro Q hQ hsep
    have bigger : progression (1:ZMod (p u)) (m u) ⊆ progression 1 (M u) :=
      image_subset_image (Finset.range_mono mf)
    refine cardinality large (Nat.sqrt_le_self _) (by omega : M u<p u) rm.le
      (T u) (inT.trans bigger) ep rp ri.le success Q ?_ hsep
    intro x hx
    obtain ⟨xl,absent⟩ := mem_filter.mp (hQ hx)
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp xl).trans_le mf),absent⟩
  · rintro ⟨H,packed⟩
    have fits' := (fits.and room).mono fun u ⟨h₁,h₂⟩ => (show m u ≤ p u by omega)
    have lower := window.mono fun u hw => (show log ((p u).sqrt:ℝ)-C ≤ (m u:ℝ)/(p u).sqrt by
      linarith only [(abs_le.mp hw).1])
    exact ⟨_,by positivity,bounded_below p m T grow cn H fits' lower packed⟩


/-- A fixed template in the host budget certifies the adaptive covering event. -/
theorem source_bound {p k B : ℕ} [NeZero p] (fit : k ≤ p) (T : Finset (ZMod p))
    (within : T.card ≤ B) :
    chance (fun A : Finset (ZMod p) => A+T=univ) k ≤ (Green39.proportionCoverable p k B:ℝ) := by
  rw [Green39PrimeAffineThreshold.source_proportion fit]
  apply Green39TypicalDifferenceSet.chance_mono
  intro A h
  exact ⟨T,within,h⟩

#print axioms source_bound

#print axioms cap_center
#print axioms equivalence

#print axioms packing_test
#print axioms cardinality

end Green39PackedTemplateEquivalence
