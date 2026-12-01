import Erdos28CompiledDigitLayers

/-! A different least-significant-digit-first program is allowed at each
word length. Its transitions may also depend on the position. With
subexponential width in the digit length, every asymptotic two-basis
recognized this way has unbounded ordered representation counts. -/

open Filter AdditiveCombinatorics Erdos28PaddedDigitRectangles Erdos28DigitBlockEncoding
  Erdos28LayeredStateRectangles Erdos28CompiledDigitLayers Erdos28NonuniformBasisRepresentations
  Erdos28WindowCoverWidth
open scoped Pointwise

namespace Erdos28SubpolynomialDigitPrograms

def recognizes (A : Set ℕ) (b L W : ℕ) : Prop :=
  ∃ q : Fin W,∃ F : ℕ → Fin W → Fin b → Fin W,∃ accept : Fin W → Prop,
    ∀ u : List (Fin b),u.length=L → (decode u∈A ↔ accept (read F 0 q u))

theorem group_digits {A : Set ℕ} {b l n W : ℕ} (machine : recognizes A b ((n+1)*l) W) :
    ∃ P : Program (b^l) n (Fin W),∀ x,number x∈A ↔ ∃ σ,run P σ x := by
  obtain ⟨q,F,accept,rec⟩ := machine
  refine ⟨program (l:=l) F accept 0 q n,?_⟩
  intro x
  have h := rec (flatten x) (flatten_length x)
  rw [flatten_decode] at h
  exact h.trans (by simpa only [Nat.zero_mul] using (program_correct F accept n 0 q x).symm)

theorem required_width {A : Set ℕ} {b l h W C : ℕ} (hb : 1 ≤ b)
    (machine : recognizes A b ((4*h+4)*l) W) (cover : ∀ z,C≤z → z∈A+A)
    (large : 2*C ≤ (b^l)^(4*h+4)) (cap : ∀ z < 2*(b^l)^(4*h+4),sumRep A z < 2^(h+1)) :
    (b^l)^(h+2) ≤ 2*W^(4*h+3) := by
  obtain ⟨P,rec⟩ := group_digits (n:=4*h+3) machine
  simpa only [Fintype.card_fin] using polynomial_width P A C cover rec cap (Nat.one_le_pow _ _ hb) large

theorem digit_windows (A : Set ℕ) (b : ℕ) (hb : 2≤b) (W : ℕ → ℕ)
    (machines : ∀ L,recognizes A b L (W L))
    (size : ∀ k : ℕ,∀ᶠ L : ℕ in atTop,(W L)^k ≤ b^L) : small_windows A := by
  apply subpolynomial_programs A b hb (fun n l => W ((n+1)*l)) _ (fun n l => group_digits (machines _))
  intro n k
  have grow : Tendsto (fun l : ℕ => (n+1)*l) atTop atTop :=
    tendsto_atTop_mono (fun l => by nlinarith : ∀ l : ℕ,l ≤ (n+1)*l) tendsto_id
  filter_upwards [grow.eventually (size (k*(n+1)))] with l h
  apply (Nat.pow_le_pow_iff_left (by omega : n+1≠0)).mp
  rw [←pow_mul,←pow_mul,Nat.mul_comm l (n+1)]
  exact h

theorem erdos_28_for_digit_programs (A : Set ℕ) (cofinite : (A+A)ᶜ.Finite)
    (b : ℕ) (hb : 2≤b) (W : ℕ → ℕ) (machines : ∀ L,recognizes A b L (W L))
    (size : ∀ k : ℕ,∀ᶠ L : ℕ in atTop,(W L)^k ≤ b^L) :
    limsup (fun z : ℕ => (sumRep A z : ℕ∞)) atTop = ⊤ :=
  host_limsup A cofinite (digit_windows A b hb W machines size)

end Erdos28SubpolynomialDigitPrograms
