import Green33ExactFiberColors
import Green33CycleSeedExamples

/-! The seven-site support has its asymptotic fiber optimum on all large
cofactors, but its forced triangle precludes equality at any cofactor above one. -/
namespace Green33CyclicTileParity
open Finset Green33ForcedLift Green33ForcedCycles Green33AllCofactorRepair
open scoped Pointwise

theorem reduction_kernel_chart (M P : ℕ+) : Nonempty (ZMod P ≃+ (reduction M P).ker) := by
  let π := reduction M P
  have onto : Function.Surjective π := fun z => ⟨place z (0:ZMod P),reduction_place z _⟩
  let quotient := QuotientAddGroup.quotientKerEquivOfSurjective π onto
  have prod := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker
  rw [Nat.card_congr quotient.toEquiv] at prod
  have hG : Nat.card (ZMod (M*P))=M.val*P.val := by rw [Nat.card_eq_fintype_card,ZMod.card]
  have hH : Nat.card (ZMod M)=M.val := Nat.card_eq_fintype_card.trans (ZMod.card _)
  rw [hG,hH] at prod
  have order := Nat.eq_of_mul_eq_mul_left M.property prod.symm
  exact ⟨(ZMod.ringEquivCongr order.symm).toAddEquiv.trans (zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic π.ker))⟩

private theorem labels_inj : Function.Injective sevenLabels := by
  change ∀ a b:Fin 7,sevenLabels a=sevenLabels b→a=b
  decide +kernel

private theorem labels_surj : ∀ a∈sevenSeed,∃ i,sevenLabels i=a := by decide +kernel

private theorem triangle :
    forced sevenSeed (sevenLabels 0) (sevenLabels 1) ∧
    forced sevenSeed (sevenLabels 1) (sevenLabels 6) ∧
    forced sevenSeed (sevenLabels 6) (sevenLabels 0) := by
  let edge := Green33CycleProfiles.Edge (sumRows (M:=17) sevenLabels)
  have cert : edge 0 1 ∧ edge 1 6 ∧ edge 6 0 := by
    unfold edge Green33CycleProfiles.Edge
    decide +kernel
  exact ⟨edge_forces_pair _ _ labels_surj cert.1,edge_forces_pair _ _ labels_surj cert.2.1,
    edge_forces_pair _ _ labels_surj cert.2.2⟩

theorem seven_square_gap (P : ℕ+) (large : 1<P.val) (s : ℕ) (square : P.val=s^2)
    (B : Finset (ZMod ((17:ℕ+)*P))) (full : B+B=univ)
    (support : ∀ x∈B,reduction 17 P x∈sevenSeed) : 7*s+1≤B.card := by
  by_contra! small
  let π := reduction 17 P
  let a (i:Fin 7) : ZMod ((17:ℕ+)*P) := place (sevenLabels i) (0:ZMod P)
  have red (i:Fin 7) : π (a i)=sevenLabels i := reduction_place _ _
  obtain ⟨σ,edges⟩ := seven_cycles
  have inj : Function.Injective (fun i=>π (a i)) := by simpa only [red] using labels_inj
  have rows (i:Fin 7) : forced sevenSeed (π (a i)) (π (a (σ i))) := by
    simpa only [red] using edge_forces_pair sevenSeed sevenLabels labels_surj (edges i)
  obtain ⟨e⟩ := reduction_kernel_chart 17 P
  obtain ⟨col,flip⟩ := forced_bipartition large π e B sevenSeed a inj σ rows support full
    (cyclic_fiber_lower 17 P) s square (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ small)
  simp only [red] at flip
  have h0 := flip 0 1 triangle.1
  have h1 := flip 1 6 triangle.2.1
  have h2 := flip 6 0 triangle.2.2
  tauto

/-- Every exact ordinary lift on these seven residue classes has strictly
more than seven times the square root of any nontrivial cofactor. -/
theorem seven_strict_lower (P : ℕ+) (large : 1<P.val)
    (B : Finset (ZMod ((17:ℕ+)*P))) (full : B+B=univ)
    (support : ∀ x∈B,reduction 17 P x∈sevenSeed) : 7*Real.sqrt P.val < B.card := by
  obtain ⟨σ,edges⟩ := seven_cycles
  have row (i:Fin 7) := edge_forces_pair sevenSeed sevenLabels labels_surj (edges i)
  have lower := cycle_cost (reduction 17 P) B sevenSeed sevenLabels labels_inj σ row P.val
    (cyclic_fiber_lower 17 P) support full
  simp only [Fintype.card_fin,Nat.cast_ofNat] at lower
  refine lt_of_le_of_ne lower ?_
  intro eq
  have rational : ¬Irrational (Real.sqrt P.val) := by
    intro irr
    have bad := irr.natCast_mul (m:=7) (by decide)
    change Irrational (7*Real.sqrt (P.val:ℝ)) at bad
    rw [eq] at bad
    exact bad ⟨(B.card:ℚ),Rat.cast_natCast _⟩
  obtain ⟨s,hs⟩ := not_not.mp (irrational_sqrt_natCast_iff.not.mp rational)
  have square : P.val=s^2 := by simpa [pow_two] using hs
  have root : Real.sqrt (P.val:ℝ)=s := by rw [square,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg s)]
  rw [root] at eq
  have impossible := seven_square_gap P large s square B full support
  have size : 7*s=B.card := by exact_mod_cast eq
  omega

#print axioms reduction_kernel_chart
#print axioms seven_square_gap
#print axioms seven_strict_lower
end Green33CyclicTileParity
