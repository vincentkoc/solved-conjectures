import HosoyaDicksonRootModels
import Erdos478PrimeProportions

/-! Exact densities of the finite truncations of the primary Hosoya tests. -/
namespace Arxiv.«2211.10788».PrimaryObstructions
open Polynomial Finset Filter Topology DicksonModels Erdos478 Erdos478.FrobeniusCounts
open Erdos478.RootMoments
open scoped Classical
noncomputable section

variable (s : Finset Nat.Primes) (r : ℕ)

private abbrev Level := s × Fin r
private abbrev Test := Level s r × Bool
private def exponent (i : Level s r) := i.1.val.val^(i.2.val+1)
private theorem exponent_pos (i : Level s r) : 0 < exponent s r i :=
  pow_pos i.1.val.property.pos _

private def form (R : Type*) [CommRing R] (i : Test s r) := model R (exponent s r i.1) i.2
private def productPoly : ℚ[X] := ∏ i : Test s r, form s r ℚ i
private abbrev K := (productPoly s r).SplittingField
local instance : Normal ℚ (K s r) := SplittingField.instNormal _

private theorem all_good (i : Test s r) :
    CollisionLaw.Good (form s r ℤ i) ∧ ((form s r ℤ i).map (Int.castRingHom (K s r))).Splits := by
  have pos := exponent_pos s r i.1
  have md := model_degree ℤ pos i.2
  refine ⟨⟨md.monic,md.natDegree_eq.symm ▸ pos,?_⟩,?_⟩
  · rw [form,model_map]; exact model_separable pos _
  · let f := algebraMap ℚ (K s r)
    have mon : (productPoly s r).Monic := monic_prod_of_monic _ _
      (fun j _ => (model_degree ℚ (exponent_pos s r j.1) j.2).monic)
    rw [form,model_map,←model_map f]
    exact (SplittingField.splits (productPoly s r)).of_dvd (mon.map f).ne_zero
      (Polynomial.map_dvd f (Finset.dvd_prod_of_mem (form s r ℚ) (mem_univ i)))

private def eventWeight (xs : Test s r → ℕ) : ℝ :=
  if ∃ i : Level s r, 0 < xs (i,false) ∧ xs (i,true)=0 then 1 else 0

/-- The finite group proportion for the obstruction union through level `r`. -/
def finiteDensity : ℝ :=
  uniform (Aut (K s r)) (fun g => eventWeight s r (fun i => fixed (K s r) (form s r ℤ i) g))

private theorem local_weight {p : ℕ} [Fact p.Prime] (h : p ≠ 11) :
    (if boundedFailure s r p then (1:ℝ) else 0) =
      eventWeight s r (fun i => primeRoots (form s r ℤ i) p) := by
  unfold eventWeight
  congr 1
  apply propext
  have key (i : Level s r) : fails (exponent s r i) p ↔
      0 < primeRoots (form s r ℤ (i,false)) p ∧ primeRoots (form s r ℤ (i,true)) p=0 := by
    have a := model_roots (exponent_pos s r i) h false
    have b := model_roots (exponent_pos s r i) h true
    simpa only [form,fails,Bool.false_eq_true,if_false,if_true,not_lt,Nat.le_zero] using
      and_congr a.symm (not_congr b.symm)
  constructor
  · rintro ⟨l,hl,e,he,her,H⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    let i : Level s r := (⟨l,hl⟩,⟨d,by omega⟩)
    exact ⟨i,(key i).mp H⟩
  · rintro ⟨i,hi⟩
    exact ⟨i.1.val,i.1.property,i.2.val+1,by omega,i.2.isLt,(key i).mpr hi⟩

/-- Ordinary prime share up to and including `X`, with denominator π(X). -/
def share (P : ℕ → Prop) (X : ℕ) : ℝ := ((X.primesLE.filter P).card:ℝ)/X.primeCounting

theorem finite_density_of_pit (pit : GapDensity.DegreeOnePrimeIdealTheorem) :
    Tendsto (share (boundedFailure s r)) atTop (𝓝 (finiteDensity s r)) := by
  let A := GapDensity.countingAverage pit
  have base := observable_mean A (form s r ℤ) (K s r) (all_good s r) (eventWeight s r)
  have lim : Tendsto (fun X => A.avg X (fun p => if boundedFailure s r p then (1:ℝ) else 0))
      atTop (𝓝 (finiteDensity s r)) := by
    apply CollisionLaw.mean_of_change A (b:=fun p => eventWeight s r
      (fun i => primeRoots (form s r ℤ i) p)) 11 _ base
    intro p hp prime
    let : Fact p.Prime := ⟨prime⟩
    exact local_weight s r (by omega)
  apply lim.congr
  intro X
  change (X.primeCounting:ℝ)⁻¹ * (∑ p ∈ X.primesLE, if boundedFailure s r p then (1:ℝ) else 0)=_
  rw [←sum_filter]
  simp [share,div_eq_inv_mul]

#print axioms finite_density_of_pit
end
end Arxiv.«2211.10788».PrimaryObstructions
