import KeithDecimalPrefixCongruence

/-! # At most one decimal hit of a fixed index in each aligned binary interval -/

open Finset
namespace KeithNumber.DecimalCounts

def decimal (N : ℕ) := (Nat.digits 10 N).reverse

def candidates (d r : ℕ) : Finset ℕ := (range (10^d)).filter (fun N ↦
  (decimal N).length=d ∧ term (decimal N) (4*(d+1)+r)=N)

private theorem place {n d j : ℕ} (len : (decimal n).length=d) (low : j<d) :
    (decimal n).getD j 0 = n/10^(d-1-j)%10 := by
  have dn : (Nat.digits 10 n).length=d := by simpa [decimal] using len
  rw [←Nat.getD_digits _ _ (by decide : 2≤10)]
  simp only [decimal,List.getD_eq_getElem?_getD]
  rw [List.getElem?_reverse' (j:=d-1-j) (by omega)]

theorem binary_interval_injective {d r : ℕ} (room : 2*(r+1)≤d) :
    Set.InjOn (fun n : ℕ ↦ n/2^(r+1)) (candidates d r) := by
  intro n hn m hm equal
  obtain ⟨_,dn,vn⟩ := mem_filter.mp hn
  obtain ⟨_,dm,vm⟩ := mem_filter.mp hm
  have rd : r<d := by omega
  have digitsAgree (j : ℕ) (jr : j≤r) : (decimal n).getD j 0 = (decimal m).getD j 0 := by
    rw [place dn (by omega),place dm (by omega)]
    have divides : 2^(r+1) ∣ 10^(d-1-j) := (pow_dvd_pow_of_dvd (by decide : (2:ℕ)∣10) _).trans
      (pow_dvd_pow _ (by omega))
    obtain ⟨f,hf⟩ := divides
    simp only [hf,←Nat.div_div_eq_div_mul,equal]
  have cong := prefix_congruence dn dm rd digitsAgree 4
  rw [vn,vm] at cong
  have modEq : m ≡ n [MOD 2^(r+1)] := Nat.modEq_iff_dvd.mpr (by exact_mod_cast cong)
  change n / 2^(r+1) = m / 2^(r+1) at equal
  have ex := Nat.mod_add_div n (2^(r+1))
  rw [←(show m%2^(r+1)=n%2^(r+1) from modEq),equal,Nat.mod_add_div] at ex
  exact ex.symm

theorem candidate_count {d r : ℕ} (room : 2*(r+1)≤d) :
    (candidates d r).card*2^(r+1) ≤ 10^d := by
  have dvs : 2^(r+1) ∣ 10^d := (pow_dvd_pow_of_dvd (by decide : (2:ℕ)∣10) _).trans
    (pow_dvd_pow _ (by omega))
  let q := 2^(r+1)
  have qp : 0<q := pow_pos (by decide) _
  have count : (candidates d r).card ≤ (range (10^d/q)).card := by
    apply card_le_card_of_injOn (fun n ↦ n/q) _ (binary_interval_injective room)
    intro n hn
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul qp,Nat.div_mul_cancel dvs]
    exact mem_range.mp (mem_filter.mp hn).1
  rw [card_range] at count
  exact (Nat.mul_le_mul_right q count).trans_eq (Nat.div_mul_cancel dvs)

end KeithNumber.DecimalCounts

#print axioms KeithNumber.DecimalCounts.binary_interval_injective
#print axioms KeithNumber.DecimalCounts.candidate_count
