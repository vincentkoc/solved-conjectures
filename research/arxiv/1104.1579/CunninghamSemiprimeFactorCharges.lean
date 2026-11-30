import CunninghamSemiprimeBandMargin
import CunninghamThreeFactorMultiplicity

/-! Three prime factors in a rough successor incur enough charge across the finite bands. -/
namespace CunninghamChain.SemiprimeSuccessor
open Finset
open scoped Classical

def cutoffCharge (h b q : ℕ) := b-Nat.log h q

def charge (h a q : ℕ) := cutoffCharge h (3*a) q

private theorem factor_cover {h b q : ℕ} (hp : 0<h) (qp : 0<q) :
    h^b ≤ q*h^(cutoffCharge h b q) := by
  have small := Nat.pow_log_le_self h qp.ne'
  have exp : b≤Nat.log h q+cutoffCharge h b q := by unfold cutoffCharge;omega
  have bound := Nat.pow_le_pow_right hp exp
  rw [pow_add] at bound
  exact bound.trans (Nat.mul_le_mul_right _ small)

private theorem list_cover {h b : ℕ} (hp : 0<h) (l : List ℕ) (pos : ∀ q∈l,0<q) :
    h^(b*l.length)≤l.prod*h^(l.map (cutoffCharge h b)).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    have one := factor_cover (b:=b) hp (pos q (by simp))
    have tail := ih (fun b hb => pos _ (by simp [hb]))
    convert Nat.mul_le_mul one tail using 1 <;>
      simp only [List.length_cons,List.prod_cons,List.map_cons,List.sum_cons,Nat.mul_add,
        Nat.mul_one,pow_add] <;> ring

theorem three_factor_charge_at {h b L n : ℕ} (hh : 4≤h) (np : 0<n) (size : n≤2*h^L+1)
    (many : 3≤n.primeFactorsList.length) :
    3*b-L ≤ (n.primeFactorsList.map (cutoffCharge h b)).sum := by
  have hp : 0<h := by omega
  let S := (n.primeFactorsList.map (cutoffCharge h b)).sum
  have covered := list_cover (b:=b) hp n.primeFactorsList
    (fun q mem => (Nat.prime_of_mem_primeFactorsList mem).pos)
  rw [Nat.prod_primeFactorsList np.ne'] at covered
  by_contra! small
  have ex : L+1+S≤3*b := by dsimp [S];omega
  have low := Nat.pow_le_pow_right hp ex
  have nine := Nat.mul_le_mul_left b many
  have high := Nat.pow_le_pow_right hp nine
  rw [show b*3=3*b by ring] at high
  have bound := low.trans (high.trans covered)
  rw [pow_add] at bound
  have cn := Nat.le_of_mul_le_mul_right bound (pow_pos hp S)
  rw [pow_succ] at cn
  have powp : 0<h^L := pow_pos hp _
  nlinarith only [size,cn,powp,Nat.mul_le_mul_left (h^L) hh]

theorem charge_by_bands_at {h a b n : ℕ} (hh : 2≤h) (nz : n≠0)
    (rough : ∀ q∈n.primeFactors, h^a≤q)
    (simple : ∀ q∈n.primeFactors, q<h^b → ¬q^2∣n) :
    (n.primeFactorsList.map (cutoffCharge h b)).sum =
      ∑ i∈Ico a b, (b-i)*((ThreeFactor.band h i (i+1)).filter fun q => q∣n).card := by
  rw [sum_list_map_count]
  have same := fun q (mem : q∈n.primeFactors) => Nat.prime_of_mem_primeFactors mem
  have hp : 1<h := by omega
  have weight (q : ℕ) (mem : q∈n.primeFactors) :
      n.primeFactorsList.count q*cutoffCharge h b q =
      ∑ i∈Ico a b, if q∈ThreeFactor.band h i (i+1) then b-i else 0 := by
    have pr := same q mem
    have qa := Nat.le_log_of_pow_le hp (rough q mem)
    have cls (i : ℕ) : q∈ThreeFactor.band h i (i+1) ↔ Nat.log h q=i := by
      rw [ThreeFactor.mem_band (by omega : 0<h)]
      constructor
      · rintro ⟨_,lo,hi⟩
        have t := Nat.le_log_of_pow_le hp lo
        have u := Nat.log_lt_of_lt_pow pr.ne_zero hi
        omega
      · rintro rfl
        exact ⟨pr,Nat.pow_log_le_self _ pr.ne_zero,Nat.lt_pow_succ_log_self hp _⟩
    simp_rw [cls]
    by_cases small : q<h^b
    · have loglt := Nat.log_lt_of_lt_pow pr.ne_zero small
      have few : ¬2≤n.factorization q := fun hi =>
        simple q mem small ((pr.pow_dvd_iff_le_factorization nz).mpr hi)
      have non := pr.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors mem)
      have cnt : n.primeFactorsList.count q=1 := by rw [Nat.primeFactorsList_count_eq];omega
      simp [cnt,cutoffCharge,qa,loglt]
    · have high := Nat.le_log_of_pow_le hp (le_of_not_gt small)
      simp [cutoffCharge,Nat.sub_eq_zero_of_le high,Nat.not_lt.mpr high]
  calc
    _ = ∑ q∈n.primeFactors, ∑ i∈Ico a b, if q∈ThreeFactor.band h i (i+1) then b-i else 0 := by
      exact sum_congr rfl (fun q hq => by simpa [nsmul_eq_mul] using weight q hq)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [←sum_filter]
      have setEq : n.primeFactors.filter (·∈ThreeFactor.band h i (i+1)) =
          (ThreeFactor.band h i (i+1)).filter (fun q => q∣n) := by
        ext q
        have pr := (ThreeFactor.mem_band (h:=h) (a:=i) (b:=i+1) (q:=q) (by omega)).mp
        simp only [mem_filter,Nat.mem_primeFactors]
        tauto
      simp [setEq,Nat.mul_comm]

theorem three_factor_charge {h a n : ℕ} (hh : 4≤h) (np : 0<n) (size : n≤2*h^(sampleExponent a)+1)
    (many : 3≤n.primeFactorsList.length) :
    9*a-sampleExponent a ≤ (n.primeFactorsList.map (charge h a)).sum := by
  rw [←show 3*(3*a)=9*a by ring]
  exact three_factor_charge_at (b:=3*a) hh np size many

theorem charge_by_bands {h a n : ℕ} (hh : 2≤h) (nz : n≠0)
    (rough : ∀ q∈n.primeFactors, h^a≤q)
    (simple : ∀ q∈n.primeFactors, q<h^(3*a) → ¬q^2∣n) :
    (n.primeFactorsList.map (charge h a)).sum =
      ∑ i∈Ico a (3*a), (3*a-i)*((ThreeFactor.band h i (i+1)).filter fun q => q∣n).card := charge_by_bands_at hh nz rough simple

#print axioms three_factor_charge_at
#print axioms charge_by_bands_at
#print axioms three_factor_charge
#print axioms charge_by_bands
end CunninghamChain.SemiprimeSuccessor
