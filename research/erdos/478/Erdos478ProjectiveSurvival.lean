import Erdos478ProjectiveCollisionCapacity
import Erdos478ReciprocalExceptionDensity
import Erdos478MixedCarrierDensity
import Erdos478PencilExceptionDensity
import Erdos478ErasureLossSum
import Erdos478SeparatedCarrierWitnesses
import Erdos478TwoExceptionalPrimeSets
import Erdos478FrequentSeparatedBands
import Erdos478HalfCreditAverage

/-! In each half of the factorial index set, an arbitrary mixture of projective and quadratic
pullbacks with small additive doubling preserves factorial collisions. -/
namespace Erdos478.ProjectiveErasures
open QuadraticPencils Finset Filter Real Topology PrimeSpacing AffineEndpointSets ProgressionErasures DoublingErasures
  GapDensity HalfDeficitDensity RootMoments
open scoped Classical
noncomputable section

def ProjectiveSurvival (K m b D p : ℕ) : Prop :=
  ∀ J∈({Ico 1 (p/2),Ioo (p/2) p} : Finset (Finset ℕ)),
    ∀ W : Finset (Finset ℕ),W.card ≤ b → (∀ w∈W,MixedCarrier p K m w) →
      let S := J \ W.biUnion id
      (S.image (fun i => i.factorial%p)).card+D ≤ S.card

theorem projective_survival_of_active (T : List (ℕ × ℕ)) {lo K m b D s : ℕ} (bands : Bands lo T)
    (many : 2*(D+((s+s+3)+(s+s+(s+2)))*b) ≤ T.length) (sp : 0 < s)
    (dim : (K+1)^4+1 ≤ s) (gap : (2*s+2)*m+1 ≤ (s-((K+1)^4+1))*(2*m+1)) :
    ∀ᶠ p : ℕ in atTop,p.Prime → Active T p →
      ¬(PencilException s (bandCap T) p (coefficientRoot (2*s+1) p) ∨
        ReciprocalException s (bandCap T) p (coefficientRoot (2*s+1) p)) → ProjectiveSurvival K m b D p := by
  let r := (s+s+3)+(s+s+(s+2))
  let n := D+r*b
  filter_upwards [separated_band_witnesses T bands many,
    (coefficient_root_grows (2*s+1)).eventually_ge_atTop 1,
    (coefficient_root_grows (2*s+1)).eventually_ge_atTop (((s+1)^((K+1)^4+1)*(K+1)^2)^(2*m+1))]
    with p avail one high pr active clear
  let : Fact p.Prime := ⟨pr⟩
  intro J half W few carrier
  obtain ⟨x,k,pairs,cap,_,sq,ends,inj,apart⟩ := avail pr active J half
  have count := erased_pairs_sum_bound J (univ : Finset (Fin n)) x (fun i => x i+k i) (fun j => j.factorial%p)
    W (fun _ => r) (fun i _ => (ends i).2) (fun i _ => (ends i).1) inj.injOn (fun i _ j _ => apart i j)
    (fun i _ => (pairs i).2.2.2) (fun w hw => mixed_pair_capacity (Nat.succ_pos K) x k pairs cap sq sp dim gap
      one (coefficient_root_covers (2*s+1) p) high (fun h => clear (Or.inl h)) (fun h => clear (Or.inr h))
      (mixed_carrier_doubling_mono (Nat.le_succ K) (carrier w hw)))
  simp only [card_univ,Fintype.card_fin,sum_const,nsmul_eq_mul,Nat.cast_id] at count
  have bound := Nat.mul_le_mul_left r few
  dsimp only [n] at count
  rw [Nat.mul_comm W.card r] at count
  exact (by dsimp only;omega)

theorem fixed_projective_density (pit : DegreeOnePrimeIdealTheorem) (K m b D : ℕ) :
    Tendsto (fun X => primeFraction X (ProjectiveSurvival K m b D)) atTop (𝓝 1) := by
  obtain ⟨s,sp,dim,gap⟩ := pencil_grid_exponents ((K+1)^4+1) m
  let A := countingAverage pit
  apply dense_of_two_exceptions pit
  intro ε ep
  obtain ⟨T,sz,bands,rare⟩ := frequent_bands A (2*(D+((s+s+3)+(s+s+(s+2)))*b)) 0 ep
  let q := fun p => PencilException s (bandCap T) p (coefficientRoot (2*s+1) p)
  let r := fun p => ReciprocalException s (bandCap T) p (coefficientRoot (2*s+1) p)
  let bad := fun p => q p ∨ r p
  refine ⟨fun p => ¬Active T p,bad,?_,?_,?_⟩
  · filter_upwards [projective_survival_of_active T bands sz.ge sp dim gap] with p good pr failed
    by_contra! neither
    exact failed (good pr neither.1 neither.2)
  · filter_upwards [rare] with X small
    change A.avg X (primeEvent (fun p => ¬Active T p))<ε at small
    rwa [show A.avg X (primeEvent (fun p => ¬Active T p))=primeFraction X (fun p => ¬Active T p)
      from ordinary_event X _] at small
  · have pos : 0<ε/2 := half_pos ep
    filter_upwards [(pencil_exception_density_zero s (bandCap T)).eventually_lt_const pos,
      (reciprocal_exception_density_zero s (bandCap T)).eventually_lt_const pos] with X h₁ h₂
    have joined := MultiplicativeErasures.prime_union_le X q r
    change primeFraction X q<ε/2 at h₁
    change primeFraction X r<ε/2 at h₂
    change primeFraction X (fun p => q p ∨ r p)<ε
    linarith only [joined,h₁,h₂]

#print axioms ProjectiveSurvival
#print axioms projective_survival_of_active
#print axioms fixed_projective_density
end
end Erdos478.ProjectiveErasures
