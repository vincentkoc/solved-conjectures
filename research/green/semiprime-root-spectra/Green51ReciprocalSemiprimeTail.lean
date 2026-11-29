import Green51SemiprimeColumnLimit

/-! # Reciprocal mass of the pairs left after removing the four small primes -/

open scoped Pointwise

namespace Green51SemiprimeReadouts

open Finset Real Green51PrimeTupleSpectra Green51FullDivisorSpectra
open scoped Classical BigOperators

noncomputable def bulk (X : ℕ) : Finset (ℕ×ℕ) :=
  (X.primesLE ×ˢ X.primesLE).filter (fun z => 7<z.1 ∧ 7<z.2 ∧ ¬ Captures 2 (z.1*z.2))

noncomputable def pairWeight (z : ℕ×ℕ) : ℝ := (z.1:ℝ)⁻¹*(z.2:ℝ)⁻¹

noncomputable def bulkMass (X : ℕ) : ℝ := ∑ z∈bulk X, pairWeight z

theorem bulk_mono : Monotone bulk := by
  intro X Y le z h
  obtain ⟨mem,cond⟩ := mem_filter.mp h
  obtain ⟨l,r⟩ := mem_product.mp mem
  have inc {p : ℕ} (hp : p∈X.primesLE) : p∈Y.primesLE :=
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans le,(Nat.mem_primesLE.mp hp).2⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨inc l,inc r⟩,cond⟩

theorem mass_mono : Monotone bulkMass := fun _ _ le =>
  sum_le_sum_of_subset_of_nonneg (bulk_mono le) (fun z _ _ => by unfold pairWeight; positivity)

theorem factor_ratios {X : ℕ} {z : ℕ×ℕ} (hz : z∈bulk X) :
    z.1≤128*z.2 ∧ z.2≤128*z.1 := by
  obtain ⟨mem,lo,hi,bad⟩ := mem_filter.mp hz
  obtain ⟨l,r⟩ := mem_product.mp mem
  have p := (Nat.mem_primesLE.mp l).2
  have q := (Nat.mem_primesLE.mp r).2
  have big {p : ℕ} (pr : p.Prime) (lo : 7<p) : 10≤p := by
    by_contra! h
    have hits := small_prime pr (by omega)
    simp [forbiddenPrimes] at hits
    omega
  constructor
  · by_contra! gap
    apply bad
    rw [mul_comm]
    exact stratum_step (stratum_prime q (big q hi)) p (by norm_num; omega)
  · by_contra! gap
    exact bad (stratum_step (stratum_prime p (big p lo)) q (by norm_num; omega))

theorem dyadic_increment {Y : ℕ} (pos : 0<Y) :
    (bulkMass (2*Y)-bulkMass Y)*(Y:ℝ)^2 ≤ 128*((2*Y).primeCounting:ℝ)^2 := by
  let S := bulk (2*Y) \ bulk Y
  have changed : bulkMass (2*Y)-bulkMass Y = ∑ z∈S,pairWeight z := by
    have eq := sum_sdiff (f:=pairWeight) (bulk_mono (show Y≤2*Y by omega))
    unfold bulkMass
    linarith only [eq]
  have size : S.card≤(2*Y).primeCounting^2 := by
    have sub := sdiff_subset (s:=bulk (2*Y)) (t:=bulk Y)
    have card := (card_le_card sub).trans (card_filter_le _ _)
    simpa [card_product,Nat.primesLE_card_eq_primeCounting,pow_two] using card
  have point (z : ℕ×ℕ) (mem : z∈S) : pairWeight z*(Y:ℝ)^2≤128 := by
    obtain ⟨hit,no⟩ := mem_sdiff.mp mem
    have ⟨cells,cond⟩ := mem_filter.mp hit
    have ⟨p,q⟩ := mem_product.mp cells
    have pp := (Nat.mem_primesLE.mp p).2
    have qp := (Nat.mem_primesLE.mp q).2
    have ratios := factor_ratios hit
    have large : Y<z.1 ∨ Y<z.2 := by
      by_contra! neither
      exact no (mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨neither.1,pp⟩,
        Nat.mem_primesLE.mpr ⟨neither.2,qp⟩⟩,cond⟩)
    have square : Y*Y≤128*(z.1*z.2) := by
      rcases large with a|b
      · have v := Nat.mul_le_mul a.le (a.le.trans ratios.1)
        nlinarith only [v]
      · have v := Nat.mul_le_mul (b.le.trans ratios.2) b.le
        nlinarith only [v]
    have rp : (0:ℝ)<z.1 := by exact_mod_cast pp.pos
    have rq : (0:ℝ)<z.2 := by exact_mod_cast qp.pos
    unfold pairWeight
    field_simp
    nlinarith only [(show (Y:ℝ)*Y≤128*((z.1:ℝ)*z.2) by exact_mod_cast square)]
  rw [changed,sum_mul]
  have upper := sum_le_sum point
  have cr : (S.card:ℝ)≤((2*Y).primeCounting:ℝ)^2 := by exact_mod_cast size
  simpa [mul_comm] using upper.trans (show (∑ _z∈S,(128:ℝ))≤128*((2*Y).primeCounting:ℝ)^2 by
    simp only [sum_const,nsmul_eq_mul]; linarith only [cr])

end Green51SemiprimeReadouts

#print axioms Green51SemiprimeReadouts.bulk
#print axioms Green51SemiprimeReadouts.pairWeight
#print axioms Green51SemiprimeReadouts.bulkMass
#print axioms Green51SemiprimeReadouts.bulk_mono
#print axioms Green51SemiprimeReadouts.mass_mono
#print axioms Green51SemiprimeReadouts.factor_ratios
#print axioms Green51SemiprimeReadouts.dyadic_increment
