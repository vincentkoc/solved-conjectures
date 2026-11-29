import HosoyaQuinticExclusionDensity

/-! Positive density of fifth-degree exclusions missed by the three earlier tests. -/
namespace Arxiv.«2211.10788».QuinticTests.Joint
open Polynomial Finset Filter Topology DicksonModels PrimaryObstructions DicksonDivisors
open Erdos478 Erdos478.FrobeniusCounts Erdos478.CollisionLaw Erdos478.RootMoments
open scoped Classical
noncomputable section

abbrev Index := QuarticTests.Test ⊕ Bool

def form (R : Type*) [CommRing R] : Index → R[X] :=
  Sum.elim (QuarticTests.form R) (model R 5)

private theorem fmap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i : Index) :
    (form R i).map f=form S i := by
  cases i with
  | inl j => exact QuarticTests.form_map f j
  | inr b => exact model_map f 5 b

private theorem monic (R : Type*) [CommRing R] [Nontrivial R] (i : Index) : (form R i).Monic := by
  cases i with
  | inl j => exact QuarticTests.form_monic R j
  | inr b => exact (model_degree R (by decide : 0<5) b).monic

private def product := ∏ i : Index, form ℚ i
private abbrev K := product.SplittingField
local instance : Normal ℚ K := SplittingField.instNormal product

private theorem good (i : Index) : Good (form ℤ i) ∧ ((form ℤ i).map (Int.castRingHom K)).Splits := by
  refine ⟨⟨monic _ _,?_,?_⟩,?_⟩
  · cases i with
    | inl j =>
      change 0 < (QuarticTests.form ℤ j).natDegree
      rw [QuarticTests.form_degree]; cases j <;> decide
    | inr b => rw [show (form ℤ (.inr b)).natDegree=5 from (model_degree ℤ (by decide : 0<5) b).natDegree_eq]; decide
  · rw [fmap]
    cases i with
    | inl j => exact QuarticTests.form_separable _ _ (QuarticTests.rational_regular j)
    | inr b => exact model_separable (by decide : 0<5) b
  · let f := algebraMap ℚ K
    have hm : product.Monic := monic_prod_of_monic _ _ (fun j _ => monic _ j)
    rw [fmap,←fmap f i]
    exact (SplittingField.splits product).of_dvd (hm.map f).ne_zero
      (Polynomial.map_dvd f (dvd_prod_of_mem (form ℚ) (mem_univ i)))

def additional (p : ℕ) := fails 5 p ∧ ¬QuarticTests.combinedObstruction p

private def event (v : Index → ℕ) : ℝ :=
  let old := fun j => v (.inl j)
  if 0 < v (.inr false) ∧ v (.inr true)=0 ∧
    ¬(QuarticTests.cubicEvent old || QuarticTests.quadraticEvent old || QuarticTests.quarticEvent old)
  then 1 else 0

private theorem local_event {p : ℕ} [Fact p.Prime] (h : p≠11) :
    event (fun i => primeRoots (form ℤ i) p)=if additional p then 1 else 0 := by
  have ⟨c,q,k⟩ := QuarticTests.local_events h
  have hs := model_roots (p:=p) (n:=5) (by decide) h false
  have ht := model_roots (p:=p) (n:=5) (by decide) h true
  simp only [if_true,if_false,Bool.false_eq_true] at hs ht
  have z : primeRoots (model ℤ 5 true) p=0 ↔ ¬∃ x : ZMod p, 11*D 5 x=27 := by
    simpa only [not_lt,Nat.le_zero] using not_congr ht
  unfold event
  change (if 0 < primeRoots (model ℤ 5 false) p ∧ primeRoots (model ℤ 5 true) p=0 ∧
    ¬(QuarticTests.cubicEvent (QuarticTests.primeCounts p) || QuarticTests.quadraticEvent (QuarticTests.primeCounts p) ||
      QuarticTests.quarticEvent (QuarticTests.primeCounts p)) then _ else _) = _
  simp only [c,q,k,hs,z,additional,fails,QuarticTests.combinedObstruction,Bool.or_eq_true,
    decide_eq_true_eq,and_assoc,or_assoc]

local instance : Fact (Nat.Prime 211) := ⟨by norm_num⟩

theorem witness_211 : additional 211 := by
  have hc : ∀ x : ZMod 211, x^3-3*x+3≠0 := by decide +kernel
  have hq := (JointExclusion.quadratic_residues (p:=211) (by norm_num)).1
  have hk : ∀ x : ZMod 211, x^4-4*x^2+5 ≠ 0 := by decide +kernel
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply (model_roots (p:=211) (n:=5) (by decide) (by decide) false).mp
    rw [(quintic_witness_counts false).2]; decide
  · intro hit
    have pos := (model_roots (p:=211) (n:=5) (by decide) (by decide) true).mpr hit
    rw [(quintic_witness_counts true).2] at pos; exact (Nat.lt_irrefl _ pos)
  · rintro (⟨⟨x,hx⟩,_⟩|q|⟨⟨x,hx⟩,_⟩)
    · exact hc x hx
    · exact (by decide : 211%44 ∉ ({13,17,21,29,41}:Finset ℕ)) (hq q)
    · apply hk x
      norm_num [D,dickson] at hx
      linear_combination hx

def density := uniform (Aut K) (fun g => event (fun i => fixed K (form ℤ i) g))

theorem density_pos : 0 < density := by
  let : NumberField K := ⟨⟩
  let : IsGalois ℚ K := { to_isSeparable := inferInstance, to_normal := SplittingField.instNormal _ }
  obtain ⟨g,hg⟩ := LocalWitness.simultaneous_witness K 211
  have witness (i : Index) : fixed K (form ℤ i) g = primeRoots (form ℤ i) 211 := by
    have hh := good i
    refine hg _ hh.1.1 ?_ hh.2 ?_
    · have sep := hh.1.2.2.map (f:=algebraMap ℚ K)
      rw [fmap,fmap] at sep
      rwa [fmap]
    · rw [fmap]
      cases i with
      | inl j =>
        apply QuarticTests.form_separable
        cases j <;> dsimp [QuarticTests.regular] <;> decide +kernel
      | inr b => exact regular_at_211 b
  have one : event (fun i => fixed K (form ℤ i) g)=1 := by
    simp_rw [witness]; rw [local_event (by decide),if_pos witness_211]
  apply div_pos _ (Nat.cast_pos.mpr Fintype.card_pos)
  apply sum_pos' (fun i _ => ?_) ⟨g,mem_univ _,one ▸ zero_lt_one⟩
  dsimp only [event]; split <;> norm_num

theorem additional_of_pit (pit : GapDensity.DegreeOnePrimeIdealTheorem) :
    Tendsto (fun X : ℕ => ((X.primesLE.filter additional).card:ℝ)/X.primeCounting)
      atTop (𝓝 density) := by
  let A := GapDensity.countingAverage pit
  have law := observable_mean A (form ℤ) K good event
  have equiv := mean_of_change A (b:=fun p => event (fun i => primeRoots (form ℤ i) p))
    (a:=fun p => if additional p then (1:ℝ) else 0) 11
    (fun p hp hprime => by let : Fact p.Prime := ⟨hprime⟩; exact (local_event (by omega)).symm) law
  apply equiv.congr
  intro X
  change (X.primeCounting:ℝ)⁻¹*(∑ p ∈ X.primesLE, if additional p then (1:ℝ) else 0)=_
  rw [←sum_filter,div_eq_inv_mul]; simp

def combined (p : ℕ) := QuarticTests.combinedObstruction p ∨ fails 5 p

theorem combined_of_pit (pit : GapDensity.DegreeOnePrimeIdealTheorem) :
    Tendsto (fun X : ℕ => ((X.primesLE.filter combined).card:ℝ)/X.primeCounting)
      atTop (𝓝 (13/36+density)) := by
  apply ((QuarticTests.union_of_pit pit).add (additional_of_pit pit)).congr
  intro X
  have disj : Disjoint (X.primesLE.filter QuarticTests.combinedObstruction)
      (X.primesLE.filter additional) := by
    apply disjoint_left.mpr
    intro p a b
    exact (mem_filter.mp b).2.2 (mem_filter.mp a).2
  have sets : X.primesLE.filter combined = X.primesLE.filter QuarticTests.combinedObstruction ∪
      X.primesLE.filter additional := by
    ext p; simp only [mem_filter,mem_union,combined,additional]; tauto
  simp only [sets,card_union_of_disjoint disj,Nat.cast_add,add_div]

theorem missing_of_pit (pit : GapDensity.DegreeOnePrimeIdealTheorem) {c : ℝ}
    (hc : c < 13/36+density) :
    ∀ᶠ X : ℕ in atTop, c < ((X.primesLE.filter CubicDensity.missesBoth).card:ℝ)/X.primeCounting := by
  filter_upwards [(combined_of_pit pit).eventually_const_lt hc] with X h
  apply h.trans_le
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card (monotone_filter_right _ ?_)
  intro p hp he
  have pr := Nat.prime_of_mem_primesLE hp
  rcases he with old|new
  · exact QuarticTests.combined_excludes pr old
  · have both := fails_excludes pr new
    exact fun n => ⟨both.1 n,both.2 n⟩

#print axioms combined_of_pit
#print axioms missing_of_pit
#print axioms witness_211
#print axioms density_pos
#print axioms additional_of_pit
end
end Arxiv.«2211.10788».QuinticTests.Joint
