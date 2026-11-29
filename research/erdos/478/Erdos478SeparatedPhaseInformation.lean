import Erdos478ArbitraryDistanceFibres
import Erdos478PairedObservationEntropy
import Erdos478PeriodicEndpointSamples

/-! # An entropy constraint on every pair of factorial phases -/
namespace Erdos478.SpacedPhases
open Finset Real WeightedInformation SampleEntropy
noncomputable section

/-- Entropy of the complete class of indices in the given window. -/
def fullEntropy (p b h m z : ℕ) :=
  entropy (part (Ico b (b+h)) (fun n => n%m) z) (fun n => n.factorial%p)

/-- The two endpoint observations apply to any real-weighted experiment on indices below the prime. -/
theorem weighted_offset {p l : ℕ} (hp : p.Prime) (hl : 0 < l) (P : Law ℕ)
    (inside : ∀ n∈P.support,n<p) :
    P.sourceEntropy ≤ P.entropy (fun n => n.factorial%p) +
      P.entropy (fun n => (n+l).factorial%p) + log l :=
  P.bounded_pair _ _ hl (endpoint_fibre hp hl P.support inside)

/-- One whole period supplies both endpoints, including a phase's return to itself. -/
theorem two_full_classes {p b h m a l : ℕ} (hp : p.Prime) (hm : 0<m) (ha : a<m)
    (hl : 0<l) (period : l≤m) (fit : b+h≤p) (big : 2≤h/m) :
    let k := h/m-1
    (k:ℝ)*(log k-log l) ≤ (k+2:ℕ)*
      (fullEntropy p b h m ((b+a)%m)+fullEntropy p b h m ((b+a+l)%m)) := by
  let k := h/m-1
  let J := progression (b+a) m k
  let f (n : ℕ) := n.factorial%p
  have count : J.card=k := progression_card _ _ hm
  have hj : J.Nonempty := card_pos.mp (by rw [count];dsimp [k];omega)
  have inside (n : ℕ) (hn : n∈J) : n<p := by
    have inside := period_hits (b:=b) (h:=h) (j:=0) ha (Nat.zero_le _) hn
    exact (mem_Ico.mp (mem_filter.mp inside).1).2.trans_le fit
  have bound := weighted_offset hp hl (uniform J hj) inside
  rw [uniform_source,count,uniform_entropy,uniform_entropy] at bound
  change log (k:ℝ)≤entropy J f+entropy J (fun n => f (n+l))+log l at bound
  have first := period_entropy f (b:=b) hm ha (Nat.zero_le m) big
  simp only [Nat.add_zero] at first
  have last := period_entropy f (b:=b) hm ha period big
  change (k:ℝ)*entropy J f≤(k+2:ℕ)*fullEntropy p b h m ((b+a)%m) at first
  change (k:ℝ)*entropy J (fun n => f (n+l))≤(k+2:ℕ)*fullEntropy p b h m ((b+a+l)%m) at last
  change (k:ℝ)*_≤(k+2:ℕ)*_
  have scale := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg k)
  linarith only [first,last,scale]

#print axioms weighted_offset
#print axioms two_full_classes
end
end Erdos478.SpacedPhases
