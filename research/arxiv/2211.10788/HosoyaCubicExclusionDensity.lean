import HosoyaCubicRootAction
import Erdos478GaloisObservables
import Erdos478PrimeProportions

/-! Prime density of the Hosoya degree-three exclusion. -/
namespace Arxiv.«2211.10788».CubicDensity
open Polynomial CubicFields

open Erdos478 Erdos478.FrobeniusCounts Erdos478.CollisionLaw Erdos478.RootMoments
open Filter Finset Topology

private theorem prime_positive {p : ℕ} (hp : p.Prime) (f : ℤ[X]) :
    0 < primeRoots f p ↔ ∃ x : ZMod p, (f.map (Int.castRingHom (ZMod p))).IsRoot x := by
  let : NeZero p := ⟨hp.ne_zero⟩
  change 0 < Nat.card (RootPairs.solutions f (ZMod p)) ↔ _
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨x,h⟩⟩,_⟩
    exact ⟨x,by simpa [IsRoot,eval_map] using h⟩
  · rintro ⟨x,h⟩
    exact ⟨⟨⟨x,by simpa [IsRoot,eval_map] using h⟩⟩,inferInstance⟩

private theorem fixed_positive (f : ℤ[X]) (g : JointField ≃ₐ[ℚ] JointField) :
    0 < fixed JointField f g ↔ ∃ x ∈ (f.map (Int.castRingHom ℚ)).rootSet JointField, g x=x := by
  classical
  change 0 < Nat.card (MulAction.fixedBy (rootType JointField f) g) ↔ _
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨⟨x,hx⟩,hg⟩⟩,_⟩
    exact ⟨x,hx,congrArg Subtype.val (MulAction.mem_fixedBy.mp hg)⟩
  · rintro ⟨x,hx,hg⟩
    exact ⟨⟨⟨⟨x,hx⟩,MulAction.mem_fixedBy.mpr (Subtype.ext hg)⟩⟩,inferInstance⟩

private lemma map_source_int (R : Type*) [CommRing R] :
    (sourceCubic ℤ).map (Int.castRingHom R) = sourceCubic R := by simp [sourceCubic,Polynomial.map_ofNat]

private lemma map_target_int (R : Type*) [CommRing R] :
    (scaledTarget ℤ).map (Int.castRingHom R) = scaledTarget R := by simp [scaledTarget,Polynomial.map_ofNat]

private noncomputable def polynomials (i : Bool) : ℤ[X] := if i then scaledTarget ℤ else sourceCubic ℤ

private noncomputable def obstructionIndicator (w : Bool → ℕ) : ℝ :=
  if 0<w false ∧ w true=0 then 1 else 0

private lemma target_root (x : JointField) :
    x ∈ (scaledTarget ℚ).rootSet JointField ↔ (scaledTarget JointField).IsRoot x := by
  have mon : (scaledTarget ℚ).Monic := by unfold scaledTarget; monicity!
  rw [mon.mem_rootSet]
  simp [scaledTarget,IsRoot.def,eval_ofNat,map_ofNat]

private theorem fixed_condition (g : JointField ≃ₐ[ℚ] JointField) :
    (0 < fixed JointField (polynomials false) g ∧ fixed JointField (polynomials true) g = 0) ↔
      ((∃ r, (sourceCubic JointField).IsRoot r ∧ g r=r) ∧
        (∀ r, (scaledTarget JointField).IsRoot r → g r ≠ r)) := by
  rw [show fixed JointField (polynomials true) g = 0 ↔ ¬ 0 < fixed JointField (polynomials true) g by omega,
    fixed_positive, fixed_positive]
  simp only [polynomials,Bool.false_eq_true,if_false,if_true,map_source_int,map_target_int,
    source_root,target_root,not_exists,not_and]

private theorem local_condition {p : ℕ} [hp : Fact p.Prime] (hne : p ≠ 11) :
    (0 < primeRoots (polynomials false) p ∧ primeRoots (polynomials true) p = 0) ↔
      DicksonDivisors.cubicObstruction p := by
  rw [show primeRoots (polynomials true) p = 0 ↔ ¬ 0 < primeRoots (polynomials true) p by omega,
    prime_positive hp.out,prime_positive hp.out,CubicFields.cubic_obstruction_iff hne]
  simp only [polynomials,Bool.false_eq_true,if_false,if_true,map_source_int,map_target_int,not_exists]

private theorem good_split (i : Bool) :
    Good (polynomials i) ∧ ((polynomials i).map (Int.castRingHom JointField)).Splits := by
  cases i
  · simp only [polynomials,Bool.false_eq_true,if_false,Good,map_source_int]
    refine ⟨⟨?_,?_,rational_separable.1⟩,source_split⟩
    · unfold sourceCubic;monicity!
    · have h : (sourceCubic ℤ).natDegree = 3 := by unfold sourceCubic; compute_degree!
      omega
  · simp only [polynomials,if_true,Good,map_target_int]
    refine ⟨⟨?_,?_,rational_separable.2⟩,target_split⟩
    · unfold scaledTarget;monicity!
    · have h : (scaledTarget ℤ).natDegree = 3 := by unfold scaledTarget; compute_degree!
      omega

private theorem uniform_indicator {G : Type*} [Fintype G] (P : G → Prop) [DecidablePred P] :
    uniform G (fun g => if P g then 1 else 0) =
      (Nat.card {g : G // P g} : ℝ) / Nat.card G := by
  classical
  change (∑ g : G, if P g then (1:ℝ) else 0) / Fintype.card G = _
  rw [←sum_filter,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  simp [Fintype.card_subtype]

private theorem group_mean [Fintype (JointField ≃ₐ[ℚ] JointField)] :
    uniform (Aut JointField) (fun g => obstructionIndicator (fun i => fixed JointField (polynomials i) g))
      = 1/9 := by
  classical
  let P (g : Aut JointField) := (∃ r, (sourceCubic JointField).IsRoot r ∧ g r=r) ∧
    (∀ r, (scaledTarget JointField).IsRoot r → g r≠r)
  have eq : (fun g : Aut JointField => obstructionIndicator (fun i => fixed JointField (polynomials i) g))
      = (fun g : Aut JointField => if P g then 1 else 0) := by
    funext g
    unfold obstructionIndicator
    by_cases h : P g
    · rw [if_pos h,if_pos ((fixed_condition g).mpr h)]
    · rw [if_neg h,if_neg ((fixed_condition g).not.mpr h)]
  rw [eq,uniform_indicator,show Nat.card {g // P g}=2 from fixed_event_card,field_group_card]
  norm_num

open scoped Classical in
/-- For either the ideal-Mertens or ordinary prime average, the degree-three
Dickson obstruction has limiting proportion one ninth. -/
theorem obstruction_mean (A : PrimeAverage) :
    Tendsto (fun X => A.avg X (fun p => if DicksonDivisors.cubicObstruction p then 1 else 0))
      atTop (𝓝 (1/9)) := by
  classical
  let : IsSplittingField ℚ JointField (sourceCubic ℚ * scaledTarget ℚ) := tower_splitting
  let : Module.Finite ℚ JointField := IsSplittingField.finiteDimensional JointField (sourceCubic ℚ * scaledTarget ℚ)
  let : Normal ℚ JointField := Normal.of_isSplittingField (sourceCubic ℚ * scaledTarget ℚ)
  have H := observable_mean A polynomials JointField good_split obstructionIndicator
  rw [group_mean] at H
  apply mean_of_change A (b:=fun p => obstructionIndicator (fun i => primeRoots (polynomials i) p)) 11 _ H
  intro p h hp
  let : Fact p.Prime := ⟨hp⟩
  have eq := local_condition (p:=p) (by omega)
  unfold obstructionIndicator
  simp only [eq]

open scoped Classical in
/-- Ordinary count using the degree-one prime ideal theorem as its analytic input. -/
theorem proportion_of_prime_ideal_theorem (pit : Erdos478.GapDensity.DegreeOnePrimeIdealTheorem) :
    Tendsto (fun X : ℕ => (((Nat.primesLE X).filter DicksonDivisors.cubicObstruction).card : ℝ) /
      X.primeCounting) atTop (𝓝 (1/9)) := by
  classical
  apply (obstruction_mean (Erdos478.GapDensity.countingAverage pit)).congr
  intro X
  change (X.primeCounting:ℝ)⁻¹ * (∑ p ∈ X.primesLE, if DicksonDivisors.cubicObstruction p then 1 else 0) = _
  rw [←sum_filter]
  simp [div_eq_inv_mul]

open scoped Classical in
/-- Logarithmically weighted prime density from the native Mertens theorem. -/
theorem logarithmic_mean :
    Tendsto (fun X : ℕ => (∑ p ∈ X.primesLE.filter DicksonDivisors.cubicObstruction, Real.log p / p) /
      Real.log X) atTop (𝓝 (1/9)) := by
  classical
  apply (obstruction_mean mertensAverage).congr
  intro X
  change (∑ p ∈ X.primesLE, (if DicksonDivisors.cubicObstruction p then (1:ℝ) else 0)*Real.log p/p) / Real.log X = _
  rw [sum_filter]
  congr 1
  apply sum_congr rfl
  intro p _
  split_ifs <;> simp

/-- Primes satisfying this predicate are absent from both diagonal sequences. -/
def missesBoth (p : ℕ) : Prop :=
  ∀ n, ¬ p ∣ lucasFibonacciSum n ∧ ¬ p ∣ lowerNeighborAtAddTwo n

open scoped Classical in
/-- Every real number below one ninth eventually bounds the ordinary fraction
of primes absent from both diagonals from below. -/
theorem eventually_missing_of_prime_ideal_theorem
    (pit : Erdos478.GapDensity.DegreeOnePrimeIdealTheorem) {c : ℝ} (hc : c < 1/9) :
    ∀ᶠ X : ℕ in atTop,
      c < (((Nat.primesLE X).filter missesBoth).card : ℝ) / X.primeCounting := by
  classical
  filter_upwards [(tendsto_order.mp (proportion_of_prime_ideal_theorem pit)).1 c hc] with X hX
  apply hX.trans_le
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ hp =>
    DicksonDivisors.cubic_excludes hp))

#print axioms obstruction_mean
#print axioms proportion_of_prime_ideal_theorem
#print axioms logarithmic_mean
#print axioms eventually_missing_of_prime_ideal_theorem

end Arxiv.«2211.10788».CubicDensity
