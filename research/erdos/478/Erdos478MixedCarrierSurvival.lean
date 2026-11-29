import Erdos478ProductCarrierPairCapacity
import Erdos478ShortPowerRelationDensity
import Erdos478SmallDoublingSurvival

/-! The same disjoint factorial collisions survive any mixture of
additively and multiplicatively small-doubling carrier erasures. -/
namespace Erdos478.MultiplicativeErasures
open Finset Filter PrimeSpacing AffineEndpointSets ProgressionErasures DoublingErasures
open scoped Classical
noncomputable section

def MixedSurvival (K m b D p : ℕ) : Prop :=
  ∀ J∈({Ico 1 (p/2),Ioo (p/2) p} : Finset (Finset ℕ)),
    ∀ W : Finset (Finset ℕ),W.card≤b → (∀ w∈W,HasCarrier p K m w ∨ ProductCarrier p K m w) →
      let S := J \ W.biUnion id
      (S.image (fun i => i.factorial % p)).card+D≤S.card

def mixedCapacity (K m : ℕ) := max (capacity K m) (wordDimension (2*K) m+1)

theorem mixed_survival_of_active (T : List (ℕ × ℕ)) {lo K m b D : ℕ} (bands : Bands lo T)
    (many : 2*(D+mixedCapacity K m*b)≤T.length) : ∀ᶠ p : ℕ in atTop,p.Prime → Active T p →
      ¬Exceptional (obstruction (capacity K m) (bandCap T)) p (coefficientRoot (capacity K m) p) →
      ¬ShortRelation (wordDimension (2*K) m) (bandCap T) p (wordRadius (wordDimension (2*K) m) p) →
      MixedSurvival K m b D p := by
  let s := capacity K m
  let d := wordDimension (2*K) m
  let r := mixedCapacity K m
  let n := D+r*b
  filter_upwards [separated_band_witnesses T bands many,
    (coefficient_root_grows s).eventually_ge_atTop 1,
    (coefficient_root_grows s).eventually_ge_atTop (growthConstant K m^(m+1)),
    (coefficient_root_grows (d+1)).eventually_ge_atTop 1,
    (coefficient_root_grows (d+1)).eventually_ge_atTop (wordConstant (2*K) m^(m+1))]
    with p avail one big pos high pr active addClear mulClear
  let : Fact p.Prime := ⟨pr⟩
  intro J half W few carrier
  obtain ⟨x,k,pairs,cap,two,sq,ends,inj,apart⟩ := avail pr active J half
  have hit (w) (hw : w∈W) : (univ.filter (fun i : Fin n => x i∈w ∨ x i+k i∈w)).card≤r := by
    rcases carrier w hw with a|h
    · exact (at_most_capacity x k pairs cap two sq one (coefficient_root_covers s p) big addClear a).trans
        (le_max_left ..)
    · exact (product_pair_capacity x k pairs cap two sq pos (coefficient_root_covers (d+1) p) high mulClear h).trans
        (le_max_right ..)
  have count := erased_pairs_sum_bound J (univ : Finset (Fin n)) x (fun i => x i+k i) (fun j => j.factorial%p)
    W (fun _ => r) (fun i _ => (ends i).2) (fun i _ => (ends i).1) inj.injOn (fun i _ j _ => apart i j)
    (fun i _ => (pairs i).2.2.2) hit
  simp only [card_univ,Fintype.card_fin,sum_const,nsmul_eq_mul,Nat.cast_id] at count
  have bound := Nat.mul_le_mul_left r few
  dsimp only [n] at count
  rw [Nat.mul_comm W.card r] at count
  exact (by dsimp only;omega)

#print axioms mixed_survival_of_active
end
end Erdos478.MultiplicativeErasures
