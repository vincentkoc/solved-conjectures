import Green39FirstQuotientAtoms

/-! # Quantitative control of the probability beyond two cosets -/

open Real Finset Green39QuotientHitLaw Green39CyclicCoverFibres Green39FirstQuotientAtoms
open Green39IndependentSliceProbability Green39SliceExtensions Green39FixedCosetCoverage
open Green39TerminalStationaryMinimum Green39FullCoverPeriods Green39PeriodicCoverSizes Green39IsolatedQuotientOrders
open scoped Classical Pointwise

namespace Green39QuotientAtomTails

variable {q d : ℕ} [NeZero q] [NeZero (q*d)]

theorem first_probability {k : ℕ} (kp : 0 < k) (dp : 0 < d) (fit : k ≤ d)
    (gap : isolated (q*d) k d 2) :
    chance (fun A : Finset (ZMod (q*d)) => terminal k A=d) k =
      chance (fun A => A+fibre (project (q:=q) (d:=d)) 0=univ) k := by
  have eq : good (fun A : Finset (ZMod (q*d)) => terminal k A=d) k =
      good (fun A => A+fibre (project (q:=q) (d:=d)) 0=univ) k := by
    ext A
    simp only [mem_good]
    exact and_congr_right fun card => one_atom (card_pos.mp (card ▸ kp)) dp fit gap
  unfold chance
  rw [eq]

theorem upper_tail {k : ℕ} (two : 2 ≤ q) (dp : 0 < d) (fit : k ≤ d) :
    chance (fun A : Finset (ZMod (q*d)) => 2*d < terminal k A) k ≤ (q:ℝ)*exp (-(2*(k:ℝ)/(q:ℝ))) := by
  let f := project (q:=q) (d:=d)
  let H := f.ker
  have sz : Nat.card H=d := kernel_size (NeZero.pos q)
  have order : Fintype.card (ZMod (q*d))=q*d := ZMod.card _
  have cap : 2*d ≤ Fintype.card (ZMod (q*d)) := by simpa only [order] using Nat.mul_le_mul_right d two
  have legal : k ≤ Fintype.card (ZMod (q*d)) := fit.trans ((by omega : d ≤ 2*d).trans cap)
  obtain ⟨T,_,high,per,tail⟩ := rounded H (a:=k) cap legal
  have mult := period_dvd T H per
  have size : T.card ≤ 2*d := multiple_le mult (by rw [sz];exact dvd_mul_left _ _) high le_rfl
  have periods : k ≤ Nat.card (Green39FullCoverPeriods.periods T) :=
    (fit.trans_eq sz.symm).trans (Nat.card_le_card_of_injective (AddSubgroup.inclusion per) (AddSubgroup.inclusion_injective _))
  have first : chance (fun A : Finset (ZMod (q*d)) => 2*d < terminal k A) k ≤ chance (fun A => A+T≠univ) k := by
    apply Green39TypicalDifferenceSet.chance_mono
    intro A small full
    exact (not_le_of_gt small) (le_of_stationary ⟨T,full,periods,size⟩)
  have index : Nat.card (ZMod (q*d) ⧸ H)=q := by
    let e := QuotientAddGroup.quotientKerEquivOfSurjective f onto
    exact (Nat.card_congr e.toEquiv).trans (by simp [Nat.card_eq_fintype_card])
  simp only [←Nat.card_eq_fintype_card] at tail
  rw [index,show Nat.card (ZMod (q*d))=q*d by simp [Nat.card_eq_fintype_card]] at tail
  apply first.trans (tail.trans ?_)
  push_cast
  have dd : (d:ℝ)≠0 := by exact_mod_cast dp.ne'
  have qq : (q:ℝ)≠0 := by exact_mod_cast (NeZero.ne q)
  apply le_of_eq
  congr 2
  field_simp

#print axioms first_probability
#print axioms upper_tail

end Green39QuotientAtomTails
