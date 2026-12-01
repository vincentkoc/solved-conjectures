import AgrawalCyclicHarmonicColumns
import AgrawalHarmonicPeriodBound
import AgrawalResidueColumnLengths

/-! A period restriction for every repeated prime of an input passing Agrawal's test. -/

open Finset Polynomial
namespace AgrawalConjecture.HarmonicPeriods

private theorem period_at_two {n r : ℕ} (h : Passes n r) (hr : 0 < r)
    (cop : n.Coprime r) (repeatP : 2^2 ∣ n) : r=1 := by
  by_contra! ne
  have one : (1 : ZMod r) ≠ 0 := by
    have hc : ((1 : ℕ) : ZMod r) ≠ 0 := by
      rw [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_one]; exact ne
    simpa only [Nat.cast_one] using hc
  have loc := local_congruence (p := 2) h hr cop repeatP
  have eq : (2 : Cyclic 2 r)*generator 2 r=2 := by linear_combination -loc
  have v := congrArg (fun f : Cyclic 2 r => f.coeff 0) eq
  have no : (0 : ZMod (2^2)) ≠ 2 := by decide
  apply no
  simpa [AddMonoidAlgebra.ofNat_def,generator,one] using v

theorem original_rows {n r p : ℕ} [Fact p.Prime] (odd : Odd p) (h : Passes n r)
    (hr : 0 < r) (cop : n.Coprime r) (repeatP : p^2 ∣ n) :
    let k := (p-1)/r
    let t := (p-1)%r
    r < p ∧ (2 ≤ r → t ≤ k ∧ r-t ≤ k-1) := by
  dsimp only
  let k := (p-1)/r
  let t := (p-1)%r
  have divide : p-1=k*r+t := by simpa [k,t,mul_comm,add_comm] using (Nat.mod_add_div (p-1) r).symm
  have ht : t<r := Nat.mod_lt _ hr
  have rows (j : ℕ) (pos : 0<j) (le : j≤r) :
      ∑ i ∈ range (if j ≤ t then k+1 else k), ((j+i*r : ℕ) : ZMod p)⁻¹ = 0 := by
    rw [←column_sum (fun x : ℕ => (x : ZMod p)⁻¹) hr ht pos le,←divide]
    exact harmonic_columns odd h hr cop repeatP j
  have small : r<p := by
    by_contra! bound
    have pp := (Fact.out : p.Prime).two_le
    have keq : k=0 := Nat.div_eq_of_lt (by omega)
    have teq : t=p-1 := Nat.mod_eq_of_lt (by omega)
    have impossible := rows 1 (by omega) hr
    simp [keq,teq,show 1≤p-1 by omega] at impossible
  exact ⟨small,fun r2 => row_lengths r2 small ht divide rows⟩

theorem repeated_prime_bound {n r p : ℕ} [Fact p.Prime] (h : Passes n r)
    (hr : 0 < r) (cop : n.Coprime r) (repeatP : p^2 ∣ n) : r*(r+1) ≤ 2*(p-1) := by
  have pp := (Fact.out : p.Prime).two_le
  by_cases one : r=1
  · subst r; omega
  rcases (Fact.out : p.Prime).eq_two_or_odd with two | odd
  · subst p; exact (one (period_at_two h hr cop repeatP)).elim
  have rows := (original_rows (Nat.odd_iff.mpr odd) h hr cop repeatP).2 (by omega)
  have pos : 0 < (p-1)/r := (Nat.div_pos (by
    have := (original_rows (Nat.odd_iff.mpr odd) h hr cop repeatP).1; omega) hr)
  have k : r+1 ≤ 2*((p-1)/r) := by
    have := Nat.mod_lt (p-1) hr; omega
  have m := Nat.mul_le_mul_left r k
  have div := Nat.mod_add_div (p-1) r
  calc r*(r+1) ≤ r*(2*((p-1)/r)) := m
    _ = 2*(r*((p-1)/r)) := by ring
    _ ≤ 2*(p-1) := Nat.mul_le_mul_left 2 (by omega)

theorem odd_prime_square_bound {n r p : ℕ} [Fact p.Prime] (odd : Odd p) (h : Passes n r)
    (hr : 0 < r) (cop : n.Coprime r) (repeatP : p^2 ∣ n) : (r+1)^2 ≤ 2*(p-1) := by
  have pp := (Fact.out : p.Prime).two_le
  by_cases one : r=1
  · subst r
    obtain ⟨u,hu⟩ := odd
    norm_num
    omega
  obtain ⟨small,rows⟩ := original_rows odd h hr cop repeatP
  obtain ⟨lt,st⟩ := rows (by omega)
  have pos := Nat.div_pos (show r ≤ p-1 by omega) hr
  have modlt := Nat.mod_lt (p-1) hr
  have len : r+1 ≤ 2*((p-1)/r) := by omega
  have both : r+1 ≤ (p-1)/r+(p-1)%r := by omega
  have prod := Nat.mul_le_mul_left (r-1) len
  have add := Nat.add_le_add prod (Nat.mul_le_mul_left 2 both)
  have div := Nat.mod_add_div (p-1) r
  generalize (p-1)/r=k at *
  generalize (p-1)%r=t at *
  generalize p-1=b at *
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp only [Nat.succ_sub_one] at add
  nlinarith only [add,div]

#print axioms AgrawalConjecture.HarmonicPeriods.odd_prime_square_bound
#print axioms AgrawalConjecture.HarmonicPeriods.original_rows
#print axioms AgrawalConjecture.HarmonicPeriods.repeated_prime_bound
end AgrawalConjecture.HarmonicPeriods
