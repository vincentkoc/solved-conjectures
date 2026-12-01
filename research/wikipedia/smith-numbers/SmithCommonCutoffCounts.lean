import SmithPrescribedMultiplier
import Mathlib.Data.Nat.GCD.Basic

/-! Count distinct Smith numbers below one cutoff, with a common prescribed divisor. -/

set_option pp.fullNames true

namespace SmithNumber.MultipleCounts

open Finset

def smithMultiples (d X : ℕ) := (Icc 1 X).filter (fun m => d ∣ m ∧ IsSmithNumber 10 m)

theorem strip_scale {v w : ℕ} (hv : v.Coprime 10) (hw : w.Coprime 10)
    {i j a b : ℕ} (eq : v*(2^i*10^a) = w*(2^j*10^b)) : v=w := by
  have dvd {u t : ℕ} (h : u.Coprime 10) {i j a b : ℕ}
      (he : u*(2^i*10^a)=t*(2^j*10^b)) : u ∣ t := by
    have two : u.Coprime 2 := h.coprime_dvd_right (by decide : 2 ∣ 10)
    exact ((two.pow_right j).mul_right (h.pow_right b)).dvd_of_dvd_mul_right
      (he ▸ dvd_mul_right u (2^i*10^a))
  exact Nat.dvd_antisymm (dvd hv eq) (dvd hw eq.symm)

theorem common_count (B : DigitInput) {n d K : ℕ} (hn : 0<n) (hd : 0<d) (ds : d ≤ 2^K)
    (room : 18*K+106 ≤ (nines n).primeFactorsList.length) :
    2^K ≤ (smithMultiples d (10^(4*n))).card := by
  classical
  let v (j : Fin (2^K)) := 10*j.val+1
  have cop (j) : (v j).Coprime 10 := by simp [v,Nat.coprime_mul_left_add_left]
  have small (j) : d*v j ≤ 2^(2*K+4) := by
    have vub : v j ≤ 16*2^K := by dsimp [v];have := j.isLt;omega
    have a := Nat.mul_le_mul ds vub
    convert! a using 1
    rw [pow_add,show 2*K=K+K by omega,pow_add]
    ring
  have supply (j : Fin (2^K)) := seed_multiplier B hn (u:=d*v j) (by dsimp [v];positivity)
    (small j) (by omega)
  choose i b _ _ smith size using supply
  let f (j : Fin (2^K)) := nines n*(d*v j*(2^(i j)*10^(b j)))
  have q : 0 < nines n := by
    have h : 1 < 10^n := Nat.one_lt_pow hn.ne' (by decide)
    dsimp [nines];omega
  have inj : Function.Injective f := by
    intro j l he
    have eq : (nines n*d)*(v j*(2^(i j)*10^(b j))) = (nines n*d)*(v l*(2^(i l)*10^(b l))) := by
      simpa [f,Nat.mul_assoc] using he
    have ve := strip_scale (cop j) (cop l) (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos q hd) eq)
    apply Fin.ext
    dsimp [v] at ve
    omega
  have sub : univ.image f ⊆ smithMultiples d (10^(4*n)) := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(smith j).2.1.1.le.trans' (by decide),size j⟩,?_,smith j⟩
    exact ⟨nines n*(v j*(2^(i j)*10^(b j))),by dsimp [f];ring⟩
  simpa [card_image_of_injective _ inj] using card_le_card sub

theorem prime_product_count (B : DigitInput) {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    {d K : ℕ} (hd : 0<d) (ds : d ≤ 2^K) (room : 18*K+106 ≤ 2^P.card) :
    2^K ≤ (smithMultiples d (10^(4*(∏ p ∈ P,p)))).card := by
  have hn : 0 < ∏ p ∈ P,p := Finset.prod_pos (fun p h => (hp p h).pos)
  exact common_count B hn hd ds (room.trans ((subset_products P hp).trans (many_factors hn)))

#print axioms SmithNumber.MultipleCounts.strip_scale
#print axioms SmithNumber.MultipleCounts.common_count
#print axioms SmithNumber.MultipleCounts.prime_product_count

end SmithNumber.MultipleCounts
