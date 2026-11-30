import Green39SuccessfulTemplateCount
import Green39PrimeFixedConfidence

/-! # Counting templates by extending a smaller successful core -/

open Finset Real Filter Topology Green39SuccessfulTemplateCount Green39FixedConfidenceThreshold
open Green39IndependentSliceProbability Green39IntervalWindowWitness Green39SharpAffineHoles
open Green39TypicalDifferenceSet
open scoped Classical Pointwise

namespace Green39SuccessfulExtensions

noncomputable local instance {p : ℕ} : DecidableEq (ZMod p) := Classical.decEq _

private theorem enlarge {p : ℕ} [NeZero p] {S T : Finset (ZMod p)} (h : S⊆T) (k : ℕ) :
    chance (fun A => A+S=univ) k ≤ chance (fun A => A+T=univ) k :=
  chance_mono k (fun A cover => by
    apply eq_univ_of_forall;intro x
    exact (add_subset_add (Subset.rfl : A⊆A) h) (cover ▸ mem_univ x))

theorem count {p k h m : ℕ} [NeZero p] {ρ : ℝ} (hm : h ≤ m) (mp : m≤p)
    (feas : feasible (ZMod p) k h ρ) :
    (p-h).choose (m-h) ≤ (useful p k m ρ).card := by
  obtain ⟨T,small,prob⟩ := feas
  obtain ⟨S,ts,_,sz⟩ := exists_subsuperset_card_eq (subset_univ T) small
    (by simpa only [card_univ,ZMod.card] using hm.trans mp)
  let choices := Sᶜ.powersetCard (m-h)
  have avoid (U : Finset (ZMod p)) (hu : U∈choices) : Disjoint S U :=
    disjoint_left.mpr fun i hi iu => (mem_compl.mp ((mem_powersetCard.mp hu).1 iu)) hi
  have n : choices.card ≤ (useful p k m ρ).card := by
    apply card_le_card_of_injOn (fun U => S∪U)
    · intro U hu
      apply useful_iff.mpr
      refine ⟨?_,prob.trans (enlarge (ts.trans subset_union_left) k)⟩
      rw [card_union_of_disjoint (avoid U hu),sz,(mem_powersetCard.mp hu).2];omega
    · intro U hu V hv eq
      change S∪U=S∪V at eq
      ext i
      have sub : i∈S∪U ↔ i∈S∪V := by rw [eq]
      by_cases hi : i∈S
      · exact iff_of_false (fun iu => (disjoint_left.mp (avoid U hu)) hi iu)
          (fun iv => (disjoint_left.mp (avoid V hv)) hi iv)
      · simpa [hi] using sub
  simpa [choices,card_compl,sz,ZMod.card] using n

theorem plenty {ρ a c : ℝ} (ro : ρ<1) (low : -log (1-ρ)<a) (gap : a<c) :
    ∀ᶠ k : ℕ in atTop, ∀ (p : ℕ) [NeZero p], p.sqrt=k →
      let h := ⌊(k:ℝ)*(log k+a)⌋₊
      let m := ⌊(k:ℝ)*(log k+c)⌋₊
      (p-h).choose (m-h) ≤ (useful p k m ρ).card := by
  let b := (-log (1-ρ)+a)/2
  have ba : b<a := by dsimp [b]; linarith only [low]
  have eb : exp (-b)<1-ρ := (lt_log_iff_exp_lt (sub_pos.mpr ro)).mp (by dsimp [b];linarith only [low])
  have tiny : Tendsto (fun k : ℕ => (log k+c)/(k:ℝ)) atTop (𝓝 0) := by
    simpa only [pow_one,←add_div,add_zero] using (Green39CouponWindowScale.log_loss 1).add
      (tendsto_const_nhds.div_atTop (a:=c) (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [witness b a ba,tiny.eventually_lt_const zero_lt_one,
    Green39CouponWindowScale.log_top.eventually_ge_atTop (-c),eventually_ge_atTop (1:ℕ)] with k win lt lg one
  intro p inst root
  obtain ⟨T,tc,yes⟩ := win p root
  have eqDec : ZMod.decidableEq p = (inferInstance : DecidableEq (ZMod p)) := Subsingleton.elim ..
  rw [eqDec] at yes
  have legal : k≤Fintype.card (ZMod p) := by simpa using (root ▸ Nat.sqrt_le_self p)
  have comp := complement_chance legal (fun A : Finset (ZMod p) => A+T=univ)
  have kr : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have sq : (k:ℝ)^2≤p := by exact_mod_cast (root ▸ Nat.sqrt_le' p)
  have fit : (k:ℝ)*(log k+c)≤p := by
    have l := (div_lt_iff₀ kr).mp lt
    nlinarith only [sq,mul_le_mul_of_nonneg_left l.le kr.le]
  have nonneg : 0≤(k:ℝ)*(log k+c) := mul_nonneg kr.le (by linarith only [lg])
  apply count (Nat.floor_le_floor (mul_le_mul_of_nonneg_left (show log k+a≤log k+c by linarith only [gap]) kr.le))
    (Nat.cast_le.mp ((Nat.floor_le nonneg).trans fit))
  exact ⟨T,tc,by linarith only [eb,yes,comp]⟩

#print axioms count
#print axioms plenty

end Green39SuccessfulExtensions
