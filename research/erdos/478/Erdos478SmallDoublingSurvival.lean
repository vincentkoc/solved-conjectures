import Erdos478SmallDoublingCollisionCapacity
import Erdos478SeparatedCarrierWitnesses
import Erdos478SublinearCoefficientHeight
import Erdos478ErasureLossSum

/-! Both surviving factorial images after erasing arbitrary subsets of any
admissible bounded-doubling carriers at the chosen power of the modulus. -/
namespace Erdos478.DoublingErasures
open Finset Filter Topology PrimeSpacing ProgressionErasures AffineEndpointSets
open scoped Classical
noncomputable section

def Survival (K m b D p : ℕ) : Prop :=
  ∀ J∈({Ico 1 (p/2),Ioo (p/2) p} : Finset (Finset ℕ)),
    ∀ W : Finset (Finset ℕ),W.card≤b → (∀ w∈W,HasCarrier p K m w) →
      let S := J \ W.biUnion id
      (S.image (fun i => i.factorial % p)).card+D≤S.card

theorem survival_of_active_bands (T : List (ℕ × ℕ)) {lo K m b D : ℕ} (bands : Bands lo T)
    (many : 2*(D+capacity K m*b)≤T.length) : ∀ᶠ p : ℕ in atTop,p.Prime → Active T p →
      ¬Exceptional (obstruction (capacity K m) (bandCap T)) p (coefficientRoot (capacity K m) p) →
      Survival K m b D p := by
  let s := capacity K m
  let n := D+s*b
  filter_upwards [separated_band_witnesses T bands many,
    (coefficient_root_grows s).eventually_ge_atTop 1,
    (coefficient_root_grows s).eventually_ge_atTop (growthConstant K m^(m+1))] with p avail one high pr active clear
  let : Fact p.Prime := ⟨pr⟩
  intro J half W few carrier
  obtain ⟨x,k,pairs,cap,two,sq,ends,inj,apart⟩ := avail pr active J half
  let loss (_w : Finset ℕ) := s
  have count := erased_pairs_sum_bound J (univ : Finset (Fin n)) x (fun i => x i+k i) (fun t => t.factorial%p)
    W loss (fun i _ => (ends i).2) (fun i _ => (ends i).1) inj.injOn (fun i _ j _ => apart i j)
    (fun i _ => (pairs i).2.2.2) (fun w hw => at_most_capacity x k pairs cap two sq one
      (coefficient_root_covers s p) high clear (carrier w hw))
  simp only [loss,card_univ,Fintype.card_fin,sum_const,nsmul_eq_mul,Nat.cast_id] at count
  have bound := Nat.mul_le_mul_left s few
  dsimp only [n] at count
  rw [Nat.mul_comm W.card s] at count
  dsimp only
  omega

#print axioms Survival
#print axioms survival_of_active_bands
end
end Erdos478.DoublingErasures
