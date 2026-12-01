import Erdos478FactorialWordBoundary
import Erdos478SignWordMeanExtraction

/-! Every nonempty product of finitely many shifted factorial Legendre
symbols has complete mean tending to zero along the primes. -/
namespace Erdos478.FactorialSignWords
open Finset
open scoped BigOperators

def shiftCutoff (S : Finset ℕ) (K H : ℕ) :=
  (range (H+1)).sup (fun h ↦ K+h+1+4*H*(K+h)+characterThreshold (S.card*h) (2*H))

theorem lag_cutoff (p : ℕ) [Fact p.Prime] (S : Finset ℕ) (ne : S.Nonempty) (K H : ℕ)
    (height : ∀ i∈S,i≤K) (large : shiftCutoff S K H≤p) {h : ℕ} (ph : 0<h) (lim : h≤H) :
    (H:ℤ)*|∑ x : ZMod p,word p S x*word p S (x+h)|≤p := by
  have hl := (le_sup (s:=range (H+1)) (f:=fun h ↦ K+h+1+4*H*(K+h)+characterThreshold (S.card*h) (2*H))
    (mem_range.mpr (show h<H+1 by omega))).trans large
  have room : K+h<p := by omega
  have mass : 4*H*(K+h)≤p := by omega
  have poly : characterThreshold (S.card*h) (2*H)≤p := by omega
  have out := positive_lag_bound p S ne K h (2*H) height ph room poly
  have mh : 4*(H:ℤ)*(K+h)≤p := by exact_mod_cast mass
  push_cast at out
  nlinarith only [out,mh]

theorem off_diagonal (p : ℕ) [Fact p.Prime] (S : Finset ℕ) (ne : S.Nonempty) (K H : ℕ)
    (height : ∀ i∈S,i≤K) (large : shiftCutoff S K H≤p) :
    ∀ a∈range H,∀ b∈range H,a≠b → (H:ℤ)*shiftedSum (word p S) a b≤p := by
  have ordered (a b : ℕ) (ab : a<b) (bh : b<H) : (H:ℤ)*shiftedSum (word p S) a b≤p := by
    rw [shifted_positive _ ab.le]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
      (lag_cutoff p S ne K H height large (h:=b-a) (by omega) (by omega))
  intro a ha b hb ne'
  rcases lt_or_gt_of_ne ne' with ab|ba
  · exact ordered a b ab (mem_range.mp hb)
  · rw [shifted_comm]
    exact ordered b a ba (mem_range.mp ha)

theorem word_cancellation (S : Finset ℕ) (ne : S.Nonempty) (M : ℕ) :
    ∃ N : ℕ,∀ (p : ℕ) [Fact p.Prime],N≤p → (M:ℤ)*|∑ x : ZMod p,word p S x|≤p := by
  refine ⟨shiftCutoff S (S.sup id) (2*M^2),?_⟩
  intro p inst large
  by_cases zero : M=0
  · simp [zero]
  · exact extract_mean _ (word_sq p S) M (Nat.pos_of_ne_zero zero)
      (off_diagonal p S ne _ _ (fun i hi ↦ le_sup (f:=id) hi) large)

end Erdos478.FactorialSignWords

#print axioms Erdos478.FactorialSignWords.shiftCutoff
#print axioms Erdos478.FactorialSignWords.lag_cutoff
#print axioms Erdos478.FactorialSignWords.off_diagonal
#print axioms Erdos478.FactorialSignWords.word_cancellation
