import Erdos478SolvableGateObservables

/-! A splitting field for the observed gaps and one side polynomial, and
the finite-group probability of passing an arbitrary root-count test. -/
namespace Erdos478.SolvableConditioning
open Polynomial Finset Filter Topology BinaryGap FirstCollision FrobeniusCounts StoppedGaps
  ConditionalGaps RootMoments SplittingDensity GapDensity GapSieve GapVariance CollisionLaw
open scoped Classical
noncomputable section

abbrev rationalSide (q : ℤ[X]) := q.map (Int.castRingHom ℚ)
def markedPolynomial (q : ℤ[X]) (s : Finset Nat.Primes) := rationalSide q * familyPoly s
abbrev MarkedField (q : ℤ[X]) (s : Finset Nat.Primes) := (markedPolynomial q s).SplittingField

theorem side_map (K : Type*) [Field K] [Algebra ℚ K] (q : ℤ[X]) :
    (rationalSide q).map (algebraMap ℚ K)=q.map (Int.castRingHom K) := by
  rw [rationalSide,Polynomial.map_map]
  exact congrArg (fun h : ℤ →+* K => q.map h) (Subsingleton.elim _ _)

theorem marked_splits {q : ℤ[X]} (hq : Good q) (s : Finset Nat.Primes) :
    (q.map (Int.castRingHom (MarkedField q s))).Splits ∧
      ∀ i∈s,((rationalGap i.val).map (algebraMap ℚ (MarkedField q s))).Splits := by
  let K := MarkedField q s
  let F := markedPolynomial q s
  have mon : (familyPoly s).Monic := monic_prod_of_monic _ _ (fun j _ => by
    have h := (GapVariance.gap_degree j).monic.map (Int.castRingHom ℚ)
    simpa [gap,rationalGap] using h)
  have fm : F.Monic := (hq.1.map _).mul mon
  have splits (a : ℚ[X]) (hd : a ∣ F) : (a.map (algebraMap ℚ K)).Splits :=
    (SplittingField.splits F).of_dvd (fm.map _).ne_zero (Polynomial.map_dvd _ hd)
  refine ⟨?_,?_⟩
  · simpa only [side_map] using
      splits (rationalSide q) (dvd_mul_right ..)
  · intro i hi
    apply splits
    exact (dvd_prod_of_mem (fun j : Nat.Primes => rationalGap j.val) hi).trans (dvd_mul_left ..)

variable (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K] [FiniteDimensional ℚ K]

omit [Normal ℚ K] [FiniteDimensional ℚ K] in
theorem side_restriction {q : ℤ[X]} [Fact (((rationalSide q).map (algebraMap ℚ K)).Splits)]
    {g h : Aut K} (same : Gal.restrict (rationalSide q) K g=Gal.restrict (rationalSide q) K h) :
    fixed K q g=fixed K q h := by
  have agree (x : rootType K q) : g • x=h • x := by
    apply Subtype.ext
    change g (x:K)=h (x:K)
    rw [← Gal.galActionHom_restrict (rationalSide q) K g x,
      ← Gal.galActionHom_restrict (rationalSide q) K h x,same]
  unfold fixed fixedCount
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun x => by simp only [MulAction.mem_fixedBy,agree]

def sideMass (q : ℤ[X]) (P : ℕ → Prop) : ℝ :=
  uniform (Aut K) (fun g => if P (fixed K q g) then 1 else 0)

theorem weighted_side_crossing {q : ℤ[X]} (sq : (q.map (Int.castRingHom K)).Splits)
    [Group.IsSolvable (rationalSide q).Gal] (P : ℕ → Prop)
    (f : Schedule) (T : ℕ) (ord : ordered f T) (three : ∀ i<T,2<(f i).val)
    (obs : ∀ i<T,obstructed (f i).val)
    (split : ∀ i<T,((rationalGap (f i).val).map (algebraMap ℚ K)).Splits)
    (z : Stakes) (pred : predictable z) (hz : legal z) {c : ℝ} (hc : 0<c) :
    uniform (Aut K) (fun g => if P (fixed K q g) ∧ crossed c z (fixedHistory K f g) T
      then (1:ℝ) else 0) ≤ sideMass K q P / c := by
  let F := rationalSide q
  let : Fact ((F.map (algebraMap ℚ K)).Splits) := ⟨by simpa only [F,side_map] using sq⟩
  let χ := Gal.restrict F K
  let w (b : F.Gal) : ℝ := if ∃ g : Aut K,χ g=b ∧ P (fixed K q g) then 1 else 0
  have wn (b) : 0≤w b := by unfold w; split <;> norm_num
  have gate (g : Aut K) : w (χ g) = if P (fixed K q g) then 1 else 0 := by
    have eqv : (∃ h : Aut K,χ h=χ g ∧ P (fixed K q h)) ↔ P (fixed K q g) := by
      constructor
      · rintro ⟨h,eq,p⟩
        rwa [side_restriction K eq] at p
      · exact fun p => ⟨g,rfl,p⟩
    simp only [w,eqv]
  have bound := conditioned_crossing K χ w wn f T ord three obs split (fun _ => z)
    (fun _ => pred) (fun _ => hz) hc
  simp_rw [gate] at bound
  refine le_trans ?_ bound
  apply uniform_mono
  intro g
  split_ifs <;> simp_all

theorem side_mass_limit (pit : DegreeOnePrimeIdealTheorem) (q : ℤ[X]) (hq : Good q)
    (sq : (q.map (Int.castRingHom K)).Splits) (P : ℕ → Prop) :
    Tendsto (fun X => fraction X (fun p => P (primeRoots q p))) atTop (𝓝 (sideMass K q P)) := by
  let w (m : ℕ) (_ : (∅ : Finset Nat.Primes) → ℕ) : ℝ := if P m then 1 else 0
  have h := joint_marked_mean K (countingAverage pit) q hq sq ∅ (by simp) w
  apply h.congr
  intro X
  exact ordinary_eq X _

#print axioms marked_splits
#print axioms side_restriction
#print axioms sideMass
#print axioms weighted_side_crossing
#print axioms side_mass_limit
end
end Erdos478.SolvableConditioning
