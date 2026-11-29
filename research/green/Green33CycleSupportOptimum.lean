import Green33CyclicSupportLifts
import Green33RealCofactorPadding

/-! When unique quotient pairs cover the labels by cycles, the coefficient
of the original seed is sharp among all supported lifts on every large cofactor. -/
namespace Green33ForcedCycles
open Finset Filter Green33ForcedLift Green33StrictReduction Green33AllCofactorRepair
open scoped Pointwise
variable {M P : ℕ+} {I : Type*} [Fintype I]

theorem supported_lower (S : Finset (ZMod M)) (label : I → ZMod M)
    (inj : Function.Injective label) (size : Fintype.card I=S.card) (σ : Equiv.Perm I)
    (rows : ∀ i, forced S (label i) (label (σ i)))
    (B : Finset (ZMod (M*P))) (full : B+B=univ) (supp : ∀ b∈B, reduction M P b∈S) :
    (S.card:ℝ)/Real.sqrt M ≤ (B.card:ℝ)/Real.sqrt (M*P:ℕ+) := by
  have cost := cycle_cost (reduction M P) B S label inj σ rows P.val (cyclic_fiber_lower M P) supp full
  rw [size] at cost
  have factor : Real.sqrt ((M*P:ℕ+):ℝ)=Real.sqrt M*Real.sqrt P := by
    change Real.sqrt ((M.val*P.val:ℕ):ℝ)=_
    rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg M.val)]
  rw [factor]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left cost (Real.sqrt_nonneg (M:ℝ))]

theorem supported_optimum (S : Finset (ZMod M)) (strict : StrictCover S) (label : I → ZMod M)
    (inj : Function.Injective label) (size : Fintype.card I=S.card) (σ : Equiv.Perm I)
    (rows : ∀ i, forced S (label i) (label (σ i))) (ε : ℝ) (eps : 0 < ε) :
    ∀ᶠ P : ℕ+ in atTop, ∃ B : Finset (ZMod (M*P)), StrictCover B ∧
      (∀ b∈B,reduction M P b∈S) ∧ |(B.card:ℝ)/Real.sqrt (M*P:ℕ+) - S.card/Real.sqrt M| < ε := by
  obtain ⟨K,lifts⟩ := supported_lifts S strict
  filter_upwards [lifts,real_cofactor_padding M S.card (Nat.cast_nonneg _) (S.card*K) ε eps] with P lift pad
  obtain ⟨B,full,supp,sizeBound⟩ := lift
  obtain ⟨b,above,_,close⟩ := pad
  have ordinary : B+B=univ := eq_univ_of_forall (fun z => by
    obtain ⟨x,hx,y,hy,_,eq⟩ := full z
    exact mem_add.mpr ⟨x,hx,y,hy,eq⟩)
  have lower := supported_lower S label inj size σ rows B ordinary supp
  have near := (abs_lt.mp close).2
  have z : (B.card:ℝ) ≤ S.card*(P.val.sqrt+(K:ℝ)*(P.val.sqrt.sqrt+1)) := by exact_mod_cast sizeBound
  push_cast at above
  have cap : (B.card:ℝ)≤b := by nlinarith only [z,above]
  have hi := div_le_div_of_nonneg_right cap (Real.sqrt_nonneg ((M*P:ℕ+):ℝ))
  refine ⟨B,full,supp,abs_lt.mpr ⟨by linarith only [lower,eps],?_⟩⟩
  linarith only [near,hi]

#print axioms supported_lower
#print axioms supported_optimum
end Green33ForcedCycles
