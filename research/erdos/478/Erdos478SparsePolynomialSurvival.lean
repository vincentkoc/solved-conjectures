import Erdos478SparsePairCapacity
import Erdos478SparseExceptionDensity
import Erdos478FinitePrimeExceptionUnion
import Erdos478ErasureLossSum
import Erdos478SeparatedCarrierWitnesses
import Erdos478TwoExceptionalPrimeSets
import Erdos478FrequentSeparatedBands
import Erdos478HalfCreditAverage

/-! Each erased subset may choose its own support size, exponents, finite-field coefficients, constant and small-doubling carrier. -/
namespace Erdos478.SparseCoordinates
open Finset Filter Real Topology PrimeSpacing AffineEndpointSets ProgressionErasures DoublingErasures
  GapDensity HalfDeficitDensity RootMoments
open scoped Classical
noncomputable section

def SparseSurvival (d K m b D p : ℕ) : Prop :=
  ∀ J∈({Ico 1 (p/2),Ioo (p/2) p} : Finset (Finset ℕ)),
    ∀ W : Finset (Finset ℕ),W.card≤b → (∀ w∈W,SparseCarrier p K m d w) →
      let S := J \ W.biUnion id
      (S.image (fun i => i.factorial%p)).card+D≤S.card

theorem sparse_survival_of_active (T : List (ℕ × ℕ)) {lo d K m b D s : ℕ} (bands : Bands lo T)
    (many : 2*(D+(d*s+(d+1))*b)≤T.length) (sp : 0<s)
    (dim : K^4+1 ≤ s) (gap : ∀ t ≤ d, (t*s+2)*m+1 ≤ (s-(K^4+1))*(t*m+1)) :
    ∀ᶠ p : ℕ in atTop,p.Prime → Active T p →
      (∀ i : Fin (d+1),¬SparseException s i d (bandCap T) p (coefficientRoot (i.val*s+1) p)) →
      SparseSurvival d K m b D p := by
  let r := d*s+(d+1)
  let n := D+r*b
  have big : ∀ᶠ p : ℕ in atTop,∀ i : Fin (d+1),
      1≤coefficientRoot (i.val*s+1) p ∧ ((s+1)^(K^4+1)*K^2)^(i.val*m+1)≤coefficientRoot (i.val*s+1) p :=
    eventually_all.mpr fun i => ((coefficient_root_grows _).eventually_ge_atTop 1).and
      ((coefficient_root_grows _).eventually_ge_atTop _)
  filter_upwards [separated_band_witnesses T bands many,big] with p avail high pr active clear
  let : Fact p.Prime := ⟨pr⟩
  intro J half W few carrier
  obtain ⟨x,k,pairs,cap,_,sq,ends,inj,apart⟩ := avail pr active J half
  have capacity (w : Finset ℕ) (hw : w∈W) :
      (univ.filter (fun i => x i∈w ∨ x i+k i∈w)).card≤r := by
    obtain ⟨t,td,hc⟩ := carrier w hw
    let j : Fin (d+1) := ⟨t,Nat.lt_succ_of_le td⟩
    have c := sparse_pair_capacity x k pairs cap sq sp dim (gap t td) (high j).1
      (coefficient_root_covers (t*s+1) p) (high j).2 (clear j) hc
    exact c.trans (Nat.add_le_add_right (Nat.mul_le_mul_right s td) _)
  have count := erased_pairs_sum_bound J (univ : Finset (Fin n)) x (fun i => x i+k i) (fun j => j.factorial%p)
    W (fun _ => r) (fun i _ => (ends i).2) (fun i _ => (ends i).1) inj.injOn (fun i _ j _ => apart i j)
    (fun i _ => (pairs i).2.2.2) capacity
  simp only [card_univ,Fintype.card_fin,sum_const,nsmul_eq_mul,Nat.cast_id] at count
  have bound := Nat.mul_le_mul_left r few
  dsimp only [n] at count
  rw [Nat.mul_comm W.card r] at count
  exact (by dsimp only;omega)

theorem fixed_sparse_density (pit : DegreeOnePrimeIdealTheorem) (d K m b D : ℕ) :
    Tendsto (fun X => primeFraction X (SparseSurvival d K m b D)) atTop (𝓝 1) := by
  obtain ⟨s,sp,dim,gap⟩ := simultaneous_grid_exponents (K^4+1) d m
  let A := countingAverage pit
  apply dense_of_two_exceptions pit
  intro ε ep
  obtain ⟨T,sz,bands,rare⟩ := frequent_bands A (2*(D+(d*s+(d+1))*b)) 0 ep
  let bad := fun (i : Fin (d+1)) p => SparseException s i d (bandCap T) p (coefficientRoot (i.val*s+1) p)
  refine ⟨fun p => ¬Active T p,fun p => ∃ i,bad i p,?_,?_,?_⟩
  · filter_upwards [sparse_survival_of_active T bands sz.ge sp dim gap] with p good pr failed
    by_contra! neither
    exact failed (good pr neither.1 neither.2)
  · filter_upwards [rare] with X small
    change A.avg X (primeEvent (fun p => ¬Active T p))<ε at small
    rwa [show A.avg X (primeEvent (fun p => ¬Active T p))=primeFraction X (fun p => ¬Active T p)
      from ordinary_event X _] at small
  · exact (finite_prime_exception_union bad (fun i => sparse_exception_density s i d (bandCap T))).eventually_lt_const ep

#print axioms SparseSurvival
#print axioms sparse_survival_of_active
#print axioms fixed_sparse_density
end
end Erdos478.SparseCoordinates
