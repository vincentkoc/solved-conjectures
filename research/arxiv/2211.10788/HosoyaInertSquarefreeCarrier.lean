import HosoyaNormProgressionTest

/-! A canonical squarefree carrier removes the divisor search from the residue test. -/

namespace Arxiv.«2211.10788».SquareSumIndices
open Finset

def inertOdd (g : ℕ) := g.primeFactors.filter fun p => p%4=3 ∧ Odd (g.factorization p)
def carrier (g : ℕ) := ∏ p∈inertOdd g, p

private theorem carrier_pos (g : ℕ) : 0<carrier g := prod_pos fun _ hp =>
  (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

theorem carrier_dvd (g : ℕ) : carrier g∣g :=
  (prod_dvd_prod_of_subset (inertOdd g) g.primeFactors id (filter_subset ..)).trans (Nat.prod_primeFactors_dvd g)

private theorem carrier_order (g p : ℕ) : (carrier g).factorization p = if p∈inertOdd g then 1 else 0 := by
  classical
  unfold carrier
  rw [Nat.factorization_prod_apply (fun k (h : k∈inertOdd g) => (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).ne_zero)]
  calc
    _ = ∑ k∈inertOdd g, if k=p then 1 else 0 := by
      apply sum_congr rfl
      intro k hk
      have kpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hk).1
      by_cases eq : k=p
      · subst p;simp [kpr.factorization_self]
      · simp only [if_neg eq]
        by_cases ppr : p.Prime
        · exact Nat.factorization_eq_zero_of_not_dvd ((Nat.prime_dvd_prime_iff_eq ppr kpr).not.mpr (Ne.symm eq))
        · simp [Nat.factorization_eq_zero_of_not_prime _ ppr]
    _ = _ := by simp

private theorem bad_order {g p : ℕ} (_hp : p.Prime) (bad : p%4=3) :
    (carrier g).factorization p=g.factorization p%2 := by
  rw [carrier_order]
  by_cases h : Odd (g.factorization p)
  · have nz : g.factorization p≠0 := by obtain ⟨k,eq⟩ := h;omega
    have mem : p∈g.primeFactors := Finsupp.mem_support_iff.mpr nz
    simp [inertOdd,mem,bad,h,Nat.odd_iff.mp h]
  · have no : p∉inertOdd g := fun x => h (mem_filter.mp x).2.2
    rw [if_neg no]
    have := Nat.odd_iff.not.mp h
    omega

theorem carrier_norm {g : ℕ} (gp : 0<g) : NormSum (g*carrier g) := by
  apply (parity_criterion _).mpr
  intro p hp bad
  rw [Nat.factorization_mul gp.ne' (carrier_pos g).ne',Finsupp.add_apply,bad_order hp bad]
  apply Nat.even_iff.mpr
  omega

private theorem carrier_div_norm {g h : ℕ} (gp : 0<g) (hp : 0<h) (norm : NormSum (g*h)) :
    carrier g∣h := by
  apply (prod_dvd_prod_of_subset (inertOdd g) h.primeFactors id ?_).trans (Nat.prod_primeFactors_dvd h)
  intro p mem
  obtain ⟨pm,bad,odd⟩ := mem_filter.mp mem
  have pr := Nat.prime_of_mem_primeFactors pm
  have par := (parity_criterion _).mp norm p pr bad
  rw [Nat.factorization_mul gp.ne' hp.ne',Finsupp.add_apply,Nat.even_iff] at par
  have od := Nat.odd_iff.mp odd
  have nz : h.factorization p≠0 := by omega
  exact Finsupp.mem_support_iff.mpr nz

theorem canonical_test {g u v : ℕ} (gp : 0<g) :
    Certificate g u v ↔ (carrier g).Coprime v ∧ u ≡ carrier g [MOD v.gcd 4] := by
  constructor
  · rintro ⟨h,hg,unit,norm,phase⟩
    have hp := Nat.pos_of_dvd_of_pos hg gp
    have dvd := carrier_div_norm gp hp norm
    have quot : NormSum (h/carrier g) := by
      apply (parity_criterion _).mpr
      intro p pr bad
      have val := (parity_criterion _).mp norm p pr bad
      rw [Nat.factorization_mul gp.ne' hp.ne',Finsupp.add_apply,Nat.even_iff] at val
      rw [Nat.factorization_div dvd,Finsupp.tsub_apply,bad_order pr bad,Nat.even_iff]
      omega
    have res := norm_compatible quot (unit.of_dvd_left (Nat.div_dvd_of_dvd dvd))
    refine ⟨unit.of_dvd_left dvd,phase.trans ?_⟩
    calc
      h = carrier g*(h/carrier g) := (Nat.mul_div_cancel' dvd).symm
      _ ≡ carrier g*1 [MOD v.gcd 4] := res.mul_left _
      _ = _ := Nat.mul_one _
  · rintro ⟨unit,phase⟩
    exact ⟨carrier g,carrier_dvd g,unit,carrier_norm gp,phase⟩

/-- This test factors only the common content of the residue and modulus. -/
def passes (r m : ℕ) : Bool :=
  let g := r.gcd m
  let K := carrier g
  let v := m/g
  decide (K.Coprime v ∧ r/g ≡ K [MOD v.gcd 4])

theorem passes_iff {r m : ℕ} (mp : 0<m) : passes r m=true ↔ ∃ x y : ℕ, x^2+y^2 ≡ r [MOD m] := by
  rw [norm_residue_iff mp]
  exact (decide_eq_true_iff).trans (canonical_test (Nat.gcd_pos_of_pos_right r mp)).symm

#print axioms carrier_dvd
#print axioms carrier_norm
#print axioms canonical_test
#print axioms passes_iff

end Arxiv.«2211.10788».SquareSumIndices
