import Green42BandedGramFactorization
import Green42WindowRootMixtures

/-! Read the trace, its shifted diagonals, and the total Gram mass from the same window factors. -/

open Finset Green42BandedGramFactorization Green42WindowCorrelationSums
open Green42IntervalRootDeficit Green42WindowRootMixtures
open scoped InnerProductSpace

namespace Green42ToeplitzRootWindows

theorem extend (f : ℕ → ℝ) {a b : ℕ} (ha : a ≤ b) (h : ∀ i, a ≤ i → f i=0) :
    (∑ i ∈ range a,f i)=∑ i ∈ range b,f i := by
  apply sum_subset (range_mono ha)
  intro i _ hi
  exact h i (by simpa using hi)

theorem translate (f : ℕ → ℝ) (p N L : ℕ) (lo : ∀ i<p, f i=0)
    (hi : ∀ i, p+N ≤ i → f i=0) (endzero : ∀ i, L ≤ i → f i=0) :
    (∑ a ∈ range N, f (p+a))=∑ i ∈ range L,f i := by
  have z := sum_eq_zero (s:=range p) fun i h => lo i (mem_range.mp h)
  calc _ = ∑ i ∈ range (p+N),f i := by rw [sum_range_add,z,zero_add]
       _ = ∑ i ∈ range (p+N+L),f i := extend f (by omega) hi
       _ = _ := (extend f (by omega) endzero).symm

def clip (L : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ := if i<L then x i else 0

theorem lag_translate (x : ℕ → ℝ) (p N L j : ℕ)
    (off : ∀ i, i<p ∨ p+N ≤ i → x i=0) :
    lag N j (fun a => clip L x (p+a)) (fun a => clip L x (p+a)) =
      ∑ i ∈ range (L-j),x i*x (i+j) := by
  let g := clip L x
  let f (i : ℕ) := g i*g (i+j)
  have a (i : ℕ) (h : i<p ∨ p+N ≤ i) : g i=0 := by simp [g,clip,off i h]
  have lo (i : ℕ) (h : i<p) : f i=0 := by simp [f,a i (Or.inl h)]
  have hi (i : ℕ) (h : p+(N-j) ≤ i) : f i=0 := by
    simp [f,a (i+j) (Or.inr (by omega))]
  have endzero (i : ℕ) (h : L-j ≤ i) : f i=0 := by simp [f,g,clip,show ¬i+j<L by omega]
  calc _ = ∑ a ∈ range (N-j), f (p+a) := by simp [lag,f,g,Nat.add_assoc]
       _ = ∑ i ∈ range (L-j), f i := translate f p (N-j) (L-j) lo hi endzero
       _ = _ := by
         apply sum_congr rfl
         intro i hi
         have q := mem_range.mp hi
         simp [f,g,clip,show i<L by omega,show i+j<L by omega]

theorem total_translate (x : ℕ → ℝ) (p N L : ℕ)
    (off : ∀ i, i<p ∨ p+N ≤ i → x i=0) :
    total N (fun a => clip L x (p+a))=∑ i ∈ range L,x i := by
  have z (i : ℕ) (h : i<p ∨ p+N ≤ i) : clip L x i=0 := by simp [clip,off i h]
  rw [total,translate _ p N L (fun i h => z i (Or.inl h)) (fun i h => z i (Or.inr h))
    (fun i h => by simp [clip,show ¬i<L by omega])]
  exact sum_congr rfl fun i hi => if_pos (mem_range.mp hi)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem read_all (v : ℕ → E) (N L : ℕ) (band : ∀ i j, i+N ≤ j → ⟪v i,v j⟫_ℝ=0) :
    ∃ a : ℕ → ℕ → ℝ,
      (∀ j, (∑ p ∈ range L, lag N j (a p) (a p)) =
        ∑ i ∈ range (L-j),⟪v i,v (i+j)⟫_ℝ) ∧
      (∑ p ∈ range L, (total N (a p))^2) =
        ∑ i ∈ range L,∑ j ∈ range L,⟪v i,v j⟫_ℝ := by
  obtain ⟨c,hc,eq⟩ := factor v N L band
  refine ⟨fun p u => clip L (c p) (p+u),?_,?_⟩
  · intro j
    calc _ = ∑ p ∈ range L, ∑ i ∈ range (L-j), c p i * c p (i+j) := by
             apply sum_congr rfl
             intro p hp
             exact lag_translate _ p N L j (hc p (mem_range.mp hp))
         _ = _ := by
           rw [sum_comm]
           apply sum_congr rfl
           intro i hi
           have q := mem_range.mp hi
           exact (eq i (by omega) (i+j) (by omega)).symm
  · calc _ = ∑ p ∈ range L, ∑ i ∈ range L, ∑ j ∈ range L, c p i * c p j := by
               apply sum_congr rfl
               intro p hp
               rw [total_translate _ p N L (hc p (mem_range.mp hp)),sq,sum_mul]
               exact sum_congr rfl fun i _ => mul_sum ..
           _ = _ := by
             rw [sum_comm]
             apply sum_congr rfl
             intro i hi
             rw [sum_comm]
             exact sum_congr rfl fun j hj => (eq i (mem_range.mp hi) j (mem_range.mp hj)).symm

end Green42ToeplitzRootWindows
