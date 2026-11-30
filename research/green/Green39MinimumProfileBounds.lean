import Green39ListExpansionMinimum

/-! # Saturation and the deterministic bounds for the whole expansion profile -/

open Finset Real Green39ListExpansionMinimum Green39ManySetCoverCatalogue
open scoped Classical Pointwise

namespace Green39MinimumProfileBounds

theorem upper {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] {k L : ℕ}
    (three : 3≤k) (eq : (Fintype.card G).sqrt=k) {A T U : Finset G}
    (cov : A+T=univ) (ku : k≤U.card) (cost : ∀ r : ℕ,(T+r • U).card ≤ L+(r+3)*k) (r : ℕ) :
    minimum k r A ≤ min (Fintype.card G) (L+r*(k-1)+6*k) := by
  apply le_min (cap ..)
  by_cases early : r≤3*k
  · apply (fixed_upper cov ku).trans ((cost r).trans ?_)
    have id : r*(k-1)+r=r*k := by
      rw [←Nat.mul_succ,show (k-1).succ=k by omega]
    rw [Nat.add_mul]
    omega
  · apply (cap ..).trans
    have ord : Fintype.card G<(k+1)^2 := by simpa [←eq] using Nat.lt_succ_sqrt' (Fintype.card G)
    have calc' : (k+1)^2 ≤ 3*k*(k-1) := by
      have id : 3*k*(k-1)+3*k=3*k*k := by rw [←Nat.mul_succ,show (k-1).succ=k by omega]
      nlinarith only [id,Nat.mul_le_mul three three,Nat.mul_le_mul_left k three,three]
    exact (ord.le.trans (calc'.trans (Nat.mul_le_mul_right _ (le_of_not_ge early)))).trans (by omega)

theorem base_lower {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] {A : Finset G}
    {k h : ℕ} {d : ℝ} (ne : A.Nonempty) (fit : k≤Fintype.card G)
    (clean : ¬smallMany k h ⌊d*k*log k⌋₊ A) : d*k*log k < minimum k h A := by
  apply Nat.lt_of_floor_lt
  by_contra! small
  obtain ⟨T,Ss,full,len,sizes,cap'⟩ := witness (h:=h) ne fit
  exact clean ⟨T,Ss,full,len,sizes,cap'.trans small⟩

theorem prime_lower {p k h r : ℕ} [NeZero p] (prime : p.Prime) (kp : 0<k) (fit : k≤p)
    {A : Finset (ZMod p)} {d e : ℝ} (ne : A.Nonempty) (hr : h≤r)
    (clean : ¬smallMany k h ⌊d*k*log k⌋₊ A)
    (absorb : e*k*log k+h*(k-1:ℕ) ≤ d*k*log k) :
    min (p:ℝ) (e*k*log k+(r:ℝ)*(k-1:ℕ)) ≤ minimum k r A := by
  have low := base_lower (h:=h) ne (by simpa using fit) clean
  have inc := prime_tail prime kp fit ne hr
  have eq : ((r-h:ℕ):ℝ)=(r:ℝ)-h := Nat.cast_sub hr
  have cast : min (p:ℝ) ((minimum k h A:ℝ)+(r-h:ℕ)*(k-1:ℕ)) ≤ minimum k r A := by exact_mod_cast inc
  apply le_trans _ cast
  apply min_le_min_left
  rw [eq]
  linarith only [low,absorb]

#print axioms upper
#print axioms base_lower
#print axioms prime_lower

end Green39MinimumProfileBounds
