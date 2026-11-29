import HosoyaPrimePowerIndices

/-! A polynomial root residue and a divisor of a Hosoya progression rarely coincide. -/
namespace Arxiv.«2211.10788».PolynomialEscape
open Finset IndexDivisors

def overlap (r d a p X : ℕ) := (range X).filter fun n =>
  n ≡ a [MOD p] ∧ p∣lucasFibonacciSum (r+d*n)

private theorem overlap_spacing {r d a p B X i j : ℕ} (dp : 0<d) (hp : p.Prime)
    (away : p≠5) (big : Nat.fib (d*B)<p) (hi : i∈overlap r d a p X)
    (hj : j∈overlap r d a p X) (lt : i<j) : i+p*B<j := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,ic,iv⟩ := mem_filter.mp hi
  obtain ⟨_,jc,jv⟩ := mem_filter.mp hj
  obtain ⟨t,eq⟩ := (Nat.modEq_iff_dvd' lt.le).mp (ic.trans jc.symm)
  have step : i+p*t=j := by omega
  have good : p∣lucasFibonacciSum ((r+d*i)+(d*p)*t) := by
    rw [←step] at jv
    simpa [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using jv
  have fib := (fibonacciStepRank_dvd_iff p (d*p) t).mp
    ((lucasFibonacciSum_dvd_after_hit_iff iv (d*p) t).mp good)
  have strip : p∣Nat.fib (d*t) := (fib_frobenius_dvd away 1 _).mp
    (by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using fib)
  have tp : 0<t := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at step;omega
  have bound : p≤Nat.fib (d*t) := Nat.le_of_dvd (Nat.fib_pos.mpr (Nat.mul_pos dp tp)) strip
  have tb : B<t := by
    by_contra! tiny
    exact (not_lt_of_ge (bound.trans (Nat.fib_mono (Nat.mul_le_mul_left d tiny)))) big
  rw [←step]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left tb hp.pos) i

theorem overlap_card_le (r d a p B X : ℕ) (dp : 0<d) (hp : p.Prime)
    (away : p≠5) (big : Nat.fib (d*B)<p) (bp : 0<B) :
    ((overlap r d a p X).card:ℝ) ≤ (X:ℝ)/((p:ℝ)*B)+1 := by
  let M := p*B
  have mp : 0<M := Nat.mul_pos hp.pos bp
  have cap := card_le_card_of_injOn (s:=overlap r d a p X) (t:=range (X/M+1)) (fun n:ℕ => n/M)
    (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hn).1).le)))
    (by
      intro i hi j hj eq
      have no {s t : ℕ} (hs : s∈overlap r d a p X) (ht : t∈overlap r d a p X)
          (same : s/M=t/M) (lt : s<t) : False := by
        have gap : s+M<t := overlap_spacing dp hp away big hs ht lt
        have q : (s+M)/M≤t/M := Nat.div_le_div_right gap.le
        rw [Nat.add_div_right _ mp,same] at q
        omega
      rcases lt_trichotomy i j with lt|eq|gt
      · exact False.elim (no hi hj eq lt)
      · exact eq
      · exact False.elim (no hj hi eq.symm gt))
  rw [card_range] at cap
  calc
    _ ≤ ((X/M+1:ℕ):ℝ) := by exact_mod_cast cap
    _ ≤ _ := by push_cast; apply add_le_add_left; simpa [M] using (Nat.cast_div_le (α:=ℝ) (m:=X) (n:=M))

#print axioms overlap_card_le
end Arxiv.«2211.10788».PolynomialEscape
