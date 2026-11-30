import HarmonicValuationThreshold

/-! # Exact valuation tails on complete base-prime digit blocks -/

namespace EswarathasanLevineConjecture.ValuationLevels

noncomputable def defect (p n : ℕ) : ℤ :=
  padicValRat p (harmonic n) + (Nat.log p n : ℤ)

/-- On a block of numbers with `k+j+1` digits, valuation defect at least
`k+1` is decided exactly by the first `k+1` digits. -/
theorem leading_digits {p k j n : ℕ} (hp : p.Prime)
    (lo : p^(k+j)≤n) (hi : n<p^(k+j+1)) :
    (k:ℤ)+1≤defect p n ↔ n/p^j ∈ harmonicNumDivisibleSet p := by
  have pos : 0<n := lt_of_lt_of_le (pow_pos hp.pos _) lo
  have logeq : Nat.log p n=k+j :=
    (Nat.log_eq_iff (Or.inr ⟨hp.one_lt,pos.ne'⟩)).mpr ⟨lo,hi⟩
  have lower : p^j≤n := (Nat.pow_le_pow_right hp.pos (by omega : j≤k+j)).trans lo
  have eq := prefix_threshold hp n j (Nat.div_pos lower (pow_pos hp.pos _))
  rw [←eq]
  simp only [defect,logeq,Nat.cast_add]
  omega

noncomputable def prefixes (p k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (p^k) (p^(k+1))).filter (·∈harmonicNumDivisibleSet p)

noncomputable def tailBlock (p k j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (p^(k+j)) (p^(k+j+1))).filter (fun n => (k:ℤ)+1≤defect p n)

theorem block_count {p : ℕ} (hp : p.Prime) (k j : ℕ) :
    (tailBlock p k j).card=(prefixes p k).card*p^j := by
  classical
  let d := p^j
  have hd : 0<d := pow_pos hp.pos _
  have e0 : p^(k+j)=p^k*d := pow_add _ _ _
  have e1 : p^(k+j+1)=p^(k+1)*d := by rw [show k+j+1=k+1+j by omega,pow_add]
  have bounds (n : ℕ) : (p^(k+j)≤n ∧ n<p^(k+j+1)) ↔
      (p^k≤n/d ∧ n/d<p^(k+1)) := by
    rw [e0,e1,Nat.le_div_iff_mul_le hd,Nat.div_lt_iff_lt_mul hd]
  have mem (n : ℕ) : n∈tailBlock p k j ↔ n/d∈prefixes p k := by
    simp only [tailBlock,prefixes,Finset.mem_filter,Finset.mem_Ico]
    constructor
    · rintro ⟨hn,hv⟩
      exact ⟨(bounds n).mp hn,(leading_digits hp hn.1 hn.2).mp hv⟩
    · rintro ⟨hpre,harm⟩
      have hn := (bounds n).mpr hpre
      exact ⟨hn,(leading_digits hp hn.1 hn.2).mpr harm⟩
  calc
    _ = ((prefixes p k) ×ˢ Finset.range d).card := by
      apply Finset.card_nbij' (fun n => (n/d,n%d)) (fun z => z.1*d+z.2)
      · intro n hn
        exact Finset.mem_product.mpr ⟨(mem n).mp hn,Finset.mem_range.mpr (Nat.mod_lt _ hd)⟩
      · intro z hz
        obtain ⟨h1,h2⟩ := Finset.mem_product.mp hz
        have h2' := Finset.mem_range.mp h2
        apply (mem _).mpr
        simpa [Nat.mul_comm z.1 d,Nat.mul_add_div hd,Nat.div_eq_of_lt h2'] using h1
      · intro n _
        exact Nat.div_add_mod' _ _
      · rintro ⟨a,b⟩ hz
        have h : b<d := Finset.mem_range.mp (Finset.mem_product.mp hz).2
        simp [Nat.mul_comm a d,Nat.mul_add_div hd,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
    _ = _ := by simp [d]

end EswarathasanLevineConjecture.ValuationLevels

#print axioms EswarathasanLevineConjecture.ValuationLevels.leading_digits
#print axioms EswarathasanLevineConjecture.ValuationLevels.block_count
