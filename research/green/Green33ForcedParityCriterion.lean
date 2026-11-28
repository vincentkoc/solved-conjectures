import Green33ForcedPairCensus
import Green33QuotientParityEndpoint

/-! Entirely quotient-side criterion with forced pairs and a finite loss estimate. -/
open Finset Filter Green33ApproximateCovers Green33StrictReduction
open scoped BigOperators Topology Pointwise
namespace Green33TwoSheetTrades
variable {m : ℕ+}

def regularPart (B S : Finset (ZMod m)) := S.filter fun c => (pairRow B c).card=2

theorem regular_restriction {B S : Finset (ZMod m)} (ok : consistentRows B S) :
    passes B (regularPart B S) ∧
      (regularPart B S)ᶜ.card+2*m.val ≤ B.card.choose 2+3*Sᶜ.card := by
  let R := regularPart B S
  obtain ⟨f,full⟩ := (certificate_iff_lift _ _).mp ok
  have two : ∀ c∈R,(pairRow B c).card=2 := fun _ hc => (mem_filter.mp hc).2
  refine ⟨(passes_iff two).mpr ((certificate_iff_lift _ _).mpr ⟨f,(filter_subset _ _).trans full⟩),?_⟩
  have bound := crowded_budget ok
  have partition := card_filter_add_card_filter_not (s:=S) (p:=fun c => (pairRow B c).card=2)
  change R.card + (S.filter fun c => (pairRow B c).card ≠ 2).card = S.card at partition
  have r := card_add_card_compl R
  have s := card_add_card_compl S
  simp only [ZMod.card] at r s
  change Rᶜ.card+_≤_
  omega

/-- A passing set of rows with e deletions yields one section lift
with at most 2e missing strict physical sums. -/
theorem lift_from_passing {B S : Finset (ZMod m)} (pass : passes B S) :
    ∃ f : ZMod m → ZMod 2, (strictSums (B.image (liftOne f)))ᶜ.card ≤ 2*Sᶜ.card := by
  obtain ⟨f,sub⟩ := (certificate_iff_lift _ _).mp ((passes_iff pass.1).mp pass)
  exact ⟨f,(hole_bounds _).2.trans (Nat.mul_le_mul_left _ (card_le_card (compl_subset_compl.mpr sub)))⟩

/-- Conversely a section lift missing h strict sums gives passing
rows with e deletions and e + 2m ≤ choose(k,2) + 3h. -/
theorem passing_from_lift (B : Finset (ZMod m)) (f : ZMod m → ZMod 2) :
    ∃ S : Finset (ZMod m), passes B S ∧ Sᶜ.card+2*m.val ≤ B.card.choose 2+
      3*(strictSums (B.image (liftOne f)))ᶜ.card := by
  let A := B.image (liftOne f)
  have ok : consistentRows B (completeRows A) := (certificate_iff_lift _ _).mpr ⟨f,Subset.rfl⟩
  obtain ⟨pass,bnd⟩ := regular_restriction ok
  exact ⟨_,pass,bnd.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (hole_bounds A).1) _)⟩

/-- Green 33 holds exactly when, at unbounded moduli m, quotient
sets of size (2+o(1))√m have a density-one family of rows with exactly
two strict pairs whose intrinsic parity equations pass all even-subfamily tests. -/
theorem green_iff_forced_parity : OrdinaryLimit ↔
    ∃ m : ℕ → ℕ+, Tendsto (fun i => (m i).val) atTop atTop ∧
    ∃ B S : ∀ i, Finset (ZMod (m i)),
      Tendsto (fun i => ((B i).card : ℝ)/Real.sqrt (m i)) atTop (𝓝 2) ∧
      Tendsto (fun i => ((S i)ᶜ.card : ℝ)/(m i : ℝ)) atTop (𝓝 0) ∧ ∀ i, passes (B i) (S i) := by
  rw [green_iff_parity]
  constructor
  · rintro ⟨m,grow,B,S,size,missing,checks⟩
    let R (i : ℕ) := regularPart (B i) (S i)
    have reg (i : ℕ) := regular_restriction (checks i)
    refine ⟨m,grow,B,R,size,?_,fun i => (reg i).1⟩
    have mp (i : ℕ) : 0 < (m i : ℝ) := by exact_mod_cast (m i).property
    have root := Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow)
    have lin : Tendsto (fun i => ((B i).card : ℝ)/(m i : ℝ)) atTop (𝓝 0) := by
      apply (size.div_atTop root).congr
      intro i
      change _/Real.sqrt (m i)/Real.sqrt (m i)=_
      rw [div_div,Real.mul_self_sqrt (mp i).le]
    have sq := size.pow 2
    simp only [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at sq
    have slots : Tendsto (fun i => ((B i).card.choose 2 : ℝ)/(m i : ℝ)) atTop (𝓝 2) := by
      have h := (sq.sub lin).div_const 2
      norm_num at h
      apply h.congr
      intro i
      rw [Nat.cast_choose_two]; ring
    have error := (slots.sub_const 2).add (missing.const_mul 3)
    simp only [sub_self,mul_zero,add_zero] at error
    apply squeeze_zero (fun i => by positivity) _ error
    intro i
    have cap : ((R i)ᶜ.card : ℝ)+2*(m i : ℝ) ≤ (B i).card.choose 2+3*((S i)ᶜ.card : ℝ) := by
      exact_mod_cast (reg i).2
    change ((R i)ᶜ.card : ℝ)/(m i : ℝ) ≤ _/(m i : ℝ)-2+3*(_/(m i : ℝ))
    field_simp [ne_of_gt (mp i)]
    linarith
  · rintro ⟨m,grow,B,S,size,missing,pass⟩
    exact ⟨m,grow,B,S,size,missing,fun i => (passes_iff (pass i).1).mp (pass i)⟩
#print axioms regular_restriction
#print axioms lift_from_passing
#print axioms passing_from_lift
#print axioms green_iff_forced_parity
end Green33TwoSheetTrades
