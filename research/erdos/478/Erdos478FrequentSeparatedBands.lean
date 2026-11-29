import Erdos478QuantitativeGapSampleTail
import Erdos478EvenGapHalfDomination
import Erdos478HalfCreditAverage

/-! Select finitely many separated gap-degree bands with arbitrarily high
joint probability among the ordinary primes. -/
namespace Erdos478.ProgressionErasures
open Finset Filter Topology PrimeSpacing GapDensity EvenGapBlocks HalfDeficitDensity RootMoments RobustHalves
open scoped Classical
noncomputable section

def Populated (lo hi p : ℕ) : Prop :=
  ∃ r : ℕ,0<r ∧ lo<2*r ∧ 2*r≤hi ∧ 0<(starts (2*r) p).card/2

private theorem bounded_mass {lo top p : ℕ} (empty : ¬Populated lo (2*top) p) :
    halfMass top p≤halfMass lo p := by
  let f := fun j => (starts (2*(j+1)) p).card/2
  have sum (n : ℕ) : halfMass n p=∑ j∈range n,f j :=
    Fin.sum_univ_eq_sum_range f n
  rw [sum,sum]
  apply sum_le_sum_of_ne_zero
  intro j hj nz
  apply mem_range.mpr
  by_contra! base
  exact empty ⟨j+1,by omega,by omega,by have := mem_range.mp hj;omega,Nat.pos_of_ne_zero nz⟩

theorem small_band_failure (A : PrimeAverage) (lo : ℕ) {ε : ℝ} (ep : 0<ε) :
    ∃ top : ℕ, ∀ᶠ X : ℕ in atTop, A.avg X (primeEvent (fun p => ¬Populated lo top p))<ε := by
  let L : ℝ := 2*(EffectiveResolvent.pairCount lo:ℝ)
  have hp : 0<ε/2 := by positivity
  obtain ⟨n,rare⟩ := small_sample_fraction A (L:=L) hp
  obtain ⟨K,dom⟩ := dominated_by_halves n
  let event := primeEvent (fun p => ¬Populated lo (2*K) p)
  have bounded : ∀ᶠ p : ℕ in atTop, p.Prime → event p≤lowSample n L p := by
    filter_upwards [dom,eventually_mass_bound lo] with p dh mh pr
    by_cases bad : ¬Populated lo (2*K) p
    · have mass := (bounded_mass bad).trans (mh pr)
      have low := (dh pr).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr mass) (by norm_num))
      simp [event,primeEvent,bad,lowSample,show totalSample n p≤L from low]
    · simp only [event,primeEvent,bad,ite_false,lowSample]
      split <;> norm_num
  obtain ⟨B,imp⟩ := eventually_atTop.mp bounded
  let tail := fun p => if B<p then event p else 0
  have same := A.finite_change (a:=event) (b:=tail) B (fun p h _ => by simp [tail,h])
  refine ⟨2*K,?_⟩
  filter_upwards [rare,same.eventually_lt_const hp] with X small change
  have mono := A.mono X (a:=tail) (b:=lowSample n L) (by
    intro p pr
    by_cases big : B<p
    · simpa [tail,big] using imp p big.le pr
    · simp only [tail,if_neg big,lowSample];split <;> norm_num)
  change A.avg X event-A.avg X tail<ε/2 at change
  change A.avg X event<ε
  linarith only [small,change,mono]

def Bands (lo : ℕ) (S : List (ℕ × ℕ)) : Prop :=
  (∀ I∈S,lo≤I.1) ∧ S.Pairwise (fun I J => I.2^2≤J.1)

def Active (S : List (ℕ × ℕ)) (p : ℕ) : Prop := ∀ I∈S,Populated I.1 I.2 p

theorem frequent_bands (A : PrimeAverage) (m lo : ℕ) {ε : ℝ} (ep : 0<ε) :
    ∃ S : List (ℕ × ℕ),S.length=m ∧ Bands lo S ∧
      ∀ᶠ X : ℕ in atTop,A.avg X (primeEvent (fun p => ¬ Active S p))<ε := by
  induction m generalizing lo ε with
  | zero =>
    refine ⟨[],rfl,by simp [Bands],?_⟩
    have eq : primeEvent (fun p => ¬Active [] p)=0 := by ext p;simp [primeEvent,Active]
    simpa only [eq,map_zero] using (Eventually.of_forall fun _ : ℕ => ep)
  | succ m ih =>
    have half : 0<ε/2 := by positivity
    obtain ⟨hi,rare⟩ := small_band_failure A lo half
    obtain ⟨S,size,⟨low,apart⟩,old⟩ := ih (max lo (hi^2)) half
    refine ⟨(lo,hi)::S,by simp [size],?_,?_⟩
    · refine ⟨?_,List.pairwise_cons.mpr ⟨fun I h => (le_max_right ..).trans (low I h),apart⟩⟩
      intro I mem
      rcases List.mem_cons.mp mem with rfl|h
      · exact le_rfl
      · exact (le_max_left ..).trans (low I h)
    · filter_upwards [rare,old] with X small other
      have comp := A.mono X (a:=primeEvent (fun p => ¬Active ((lo,hi)::S) p))
        (b:=primeEvent (fun p => ¬Populated lo hi p)+primeEvent (fun p => ¬Active S p)) (by
          intro p _
          have eq : Active ((lo,hi)::S) p ↔ Populated lo hi p ∧ Active S p := by simp [Active]
          by_cases h : Populated lo hi p <;> by_cases q : Active S p <;>
            simp [primeEvent,eq,h,q,Pi.add_apply])
      rw [map_add] at comp
      linarith only [comp,small,other]

#print axioms small_band_failure
#print axioms frequent_bands
end
end Erdos478.ProgressionErasures
