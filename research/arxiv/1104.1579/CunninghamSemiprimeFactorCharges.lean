import CunninghamSemiprimeBandMargin
import CunninghamThreeFactorMultiplicity

/-! Three prime factors in a rough successor incur enough charge across the finite bands. -/
namespace CunninghamChain.SemiprimeSuccessor
open Finset
open scoped Classical

def charge (h a q : ℕ) := 3*a-Nat.log h q

private theorem factor_cover {h a q : ℕ} (hp : 0<h) (qp : 0<q) :
    h^(3*a) ≤ q*h^(charge h a q) := by
  have small := Nat.pow_log_le_self h qp.ne'
  have exp : 3*a≤Nat.log h q+charge h a q := by unfold charge;omega
  have bound := Nat.pow_le_pow_right hp exp
  rw [pow_add] at bound
  exact bound.trans (Nat.mul_le_mul_right _ small)

private theorem list_cover {h a : ℕ} (hp : 0<h) (l : List ℕ) (pos : ∀ q∈l,0<q) :
    h^(3*a*l.length)≤l.prod*h^(l.map (charge h a)).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    have one := factor_cover (a:=a) hp (pos q (by simp))
    have tail := ih (fun b hb => pos _ (by simp [hb]))
    convert Nat.mul_le_mul one tail using 1 <;>
      simp only [List.length_cons,List.prod_cons,List.map_cons,List.sum_cons,Nat.mul_add,
        Nat.mul_one,pow_add] <;> ring

theorem three_factor_charge {h a n : ℕ} (hh : 4≤h) (np : 0<n) (size : n≤2*h^(sampleExponent a)+1)
    (many : 3≤n.primeFactorsList.length) :
    9*a-sampleExponent a ≤ (n.primeFactorsList.map (charge h a)).sum := by
  have hp : 0<h := by omega
  let S := (n.primeFactorsList.map (charge h a)).sum
  have covered := list_cover (a:=a) hp n.primeFactorsList
    (fun q mem => (Nat.prime_of_mem_primeFactorsList mem).pos)
  rw [Nat.prod_primeFactorsList np.ne'] at covered
  by_contra! small
  have ex : sampleExponent a+1+S≤9*a := by dsimp [S];omega
  have low := Nat.pow_le_pow_right hp ex
  have nine := Nat.mul_le_mul_left (3*a) many
  have high := Nat.pow_le_pow_right hp nine
  rw [show 3*a*3=9*a by ring] at high
  have bound := low.trans (high.trans covered)
  rw [pow_add] at bound
  have cn := Nat.le_of_mul_le_mul_right bound (pow_pos hp S)
  rw [pow_succ] at cn
  have powp : 0<h^sampleExponent a := pow_pos hp _
  nlinarith only [size,cn,powp,Nat.mul_le_mul_left (h^sampleExponent a) hh]

theorem charge_by_bands {h a n : ℕ} (hh : 2≤h) (nz : n≠0)
    (rough : ∀ q∈n.primeFactors, h^a≤q)
    (simple : ∀ q∈n.primeFactors, q<h^(3*a) → ¬q^2∣n) :
    (n.primeFactorsList.map (charge h a)).sum =
      ∑ i∈Ico a (3*a), (3*a-i)*((ThreeFactor.band h i (i+1)).filter fun q => q∣n).card := by
  rw [sum_list_map_count]
  have same := fun q (mem : q∈n.primeFactors) => Nat.prime_of_mem_primeFactors mem
  have hp : 1<h := by omega
  have weight (q : ℕ) (mem : q∈n.primeFactors) :
      n.primeFactorsList.count q*charge h a q =
      ∑ i∈Ico a (3*a), if q∈ThreeFactor.band h i (i+1) then 3*a-i else 0 := by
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
    by_cases small : q<h^(3*a)
    · have loglt := Nat.log_lt_of_lt_pow pr.ne_zero small
      have few : ¬2≤n.factorization q := fun hi =>
        simple q mem small ((pr.pow_dvd_iff_le_factorization nz).mpr hi)
      have non := pr.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors mem)
      have cnt : n.primeFactorsList.count q=1 := by rw [Nat.primeFactorsList_count_eq];omega
      simp [cnt,charge,qa,loglt]
    · have high := Nat.le_log_of_pow_le hp (le_of_not_gt small)
      simp [charge,Nat.sub_eq_zero_of_le high,Nat.not_lt.mpr high]
  calc
    _ = ∑ q∈n.primeFactors, ∑ i∈Ico a (3*a), if q∈ThreeFactor.band h i (i+1) then 3*a-i else 0 := by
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

#print axioms three_factor_charge
#print axioms charge_by_bands
end CunninghamChain.SemiprimeSuccessor
