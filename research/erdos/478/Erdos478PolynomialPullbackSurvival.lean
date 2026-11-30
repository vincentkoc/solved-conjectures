import Erdos478PolynomialErasureCapacity
import Erdos478PolynomialExceptionDensity
import Erdos478ErasureLossSum
import Erdos478SeparatedCarrierWitnesses
import Erdos478TwoExceptionalPrimeSets
import Erdos478FrequentSeparatedBands
import Erdos478HalfCreditAverage

/-! Polynomial pullbacks of small-doubling carriers preserve a factorial deficit in both halves. -/
namespace Erdos478.PolynomialErasures
open Finset Filter Real Topology PrimeSpacing AffineEndpointSets ProgressionErasures DoublingErasures
  GapDensity HalfDeficitDensity RootMoments
open scoped Classical
noncomputable section

def CoordinateSurvival (K m b D d a h p : ℕ) : Prop :=
  ∀ J∈({Ico 1 (p/2),Ioo (p/2) p} : Finset (Finset ℕ)),
    ∀ W : Finset (Finset ℕ),W.card ≤ b → (∀ w∈W,PolynomialCarrier p K m d a h w) →
      let S := J \ W.biUnion id
      (S.image (fun i => i.factorial%p)).card+D ≤ S.card

theorem polynomial_survival_of_active (T : List (ℕ × ℕ)) {lo K m b D d a h q s u : ℕ} (bands : Bands lo T)
    (many : 2*(D+(s+(2*d+6))*b) ≤ T.length) (qp : 0<q) (sp : 0<s) (hp : 0<h) (cal : h*u=q*a)
    (dim : (2*K)^4+1 ≤ s) (gap : q*m+1 ≤ (s-((2*K)^4+1))*(m+1)) :
    ∀ᶠ p : ℕ in atTop,p.Prime → Active T p →
      ¬CoordinateException s (bandCap T) d p ((coefficientRoot (q-1) p)^u) (coefficientRoot (q-1) p) →
      CoordinateSurvival K m b D d a h p := by
  let r := s+(2*d+6)
  let n := D+r*b
  filter_upwards [separated_band_witnesses T bands many,
    (coefficient_root_grows (q-1)).eventually_ge_atTop 1,
    (coefficient_root_grows (q-1)).eventually_ge_atTop (((s+1)^((2*K)^4+1)*(2*K)^2)^(m+1))]
    with p avail one high pr active clear
  let : Fact p.Prime := ⟨pr⟩
  have cover := coefficient_root_covers (q-1) p
  rw [Nat.sub_add_cancel qp] at cover
  intro J half W few carrier
  obtain ⟨x,k,pairs,cap,_,sq,ends,inj,apart⟩ := avail pr active J half
  have count := erased_pairs_sum_bound J (univ : Finset (Fin n)) x (fun i => x i+k i) (fun j => j.factorial%p)
    W (fun _ => r) (fun i _ => (ends i).2) (fun i _ => (ends i).1) inj.injOn (fun i _ j _ => apart i j)
    (fun i _ => (pairs i).2.2.2) (fun w hw => polynomial_pair_capacity x k pairs cap sq sp hp cal dim gap
      one cover high clear (carrier w hw))
  simp only [card_univ,Fintype.card_fin,sum_const,nsmul_eq_mul,Nat.cast_id] at count
  have bound := Nat.mul_le_mul_left r few
  dsimp only [n] at count
  rw [Nat.mul_comm W.card r] at count
  exact (by dsimp only;omega)

theorem fixed_polynomial_density (pit : DegreeOnePrimeIdealTheorem) {d a h : ℕ} (K m b D : ℕ)
    (height : a*(d+1)*(m+1)<h) :
    Tendsto (fun X => primeFraction X (CoordinateSurvival K m b D d a h)) atTop (𝓝 1) := by
  obtain ⟨q,s,u,qp,sp,cal,budget,dim,gap⟩ := calibrated_exponents height ((2*K)^4+1)
  let A := countingAverage pit
  apply dense_of_two_exceptions pit
  intro ε ep
  obtain ⟨T,sz,bands,rare⟩ := frequent_bands A (2*(D+(s+(2*d+6))*b)) 0 ep
  let bad := fun p => CoordinateException s (bandCap T) d p ((coefficientRoot (q-1) p)^u) (coefficientRoot (q-1) p)
  refine ⟨fun p => ¬Active T p,bad,?_,?_,?_⟩
  · filter_upwards [polynomial_survival_of_active T bands sz.ge qp sp (show 0<h by omega) cal dim gap]
      with p good pr failed
    by_contra! neither
    exact failed (good pr neither.1 neither.2)
  · filter_upwards [rare] with X small
    change A.avg X (primeEvent (fun p => ¬Active T p))<ε at small
    rwa [show A.avg X (primeEvent (fun p => ¬Active T p))=primeFraction X (fun p => ¬Active T p)
      from ordinary_event X _] at small
  · exact (polynomial_exception_density_zero s (bandCap T) d u (q-1) budget).eventually_lt_const ep

#print axioms CoordinateSurvival
#print axioms polynomial_survival_of_active
#print axioms fixed_polynomial_density
end
end Erdos478.PolynomialErasures
