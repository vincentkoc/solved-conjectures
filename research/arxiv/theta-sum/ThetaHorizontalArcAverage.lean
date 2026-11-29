import ThetaHorizontalPrimeArcs

/-! Average cost across short multipliers of deleting every row in narrow rational arcs. -/
namespace Arxiv.«2501.03234».ThetaHorizontalArcAverage
open Finset ThetaHorizontalRationalArcs
noncomputable section
open scoped Classical

def hits (p d M Q H : ℕ) : Finset ℕ := (Ico 1 M).filter (fun j => near p j d Q H)

theorem witness {p d j Q H : ℕ} (hd : 0 < d) (hcop : p.Coprime (4*d)) (h : near p j d Q H) :
    ∃ w∈forms Q H,(d:ℤ)∣value p j w := by
  obtain ⟨q,hq,m,hm⟩ := h
  refine ⟨(q,(q:ℤ)*(numerator p j d).val-((4*d:ℕ):ℤ)*m),mem_product.mpr ⟨hq,hm⟩,?_⟩
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (form_dvd hd hcop m))

theorem unique {p d M Q H : ℕ} (hd : Q*M < d) (hcop : p.Coprime (4*d)) :
    (hits p d M Q H).card ≤ Q*(2*H+1) := by
  classical
  let J := hits p d M Q H
  have en (j : ℕ) (hj : j∈J) := witness (by omega : 0 < d) hcop (mem_filter.mp hj).2
  let f (j : ℕ) := if h : j∈J then (en j h).choose else (0,0)
  have props (j : ℕ) (hj : j∈J) : f j∈forms Q H ∧ (d:ℤ)∣value p j (f j) := by
    simpa only [f,dif_pos hj] using (en j hj).choose_spec
  have hi : Set.InjOn f J := by
    intro j hj l hl he
    let w := f j
    have hq := mem_Icc.mp (mem_product.mp (props j hj).1).1
    have h₁ := (props j hj).2
    have h₂ := (props l hl).2
    rw [←he] at h₂
    have hdiv := dvd_sub h₂ h₁
    have heq : value p l w-value p j w=((w.1*l:ℕ):ℤ)-((w.1*j:ℕ):ℤ) := by simp [value]
    rw [show f j=w from rfl,heq] at hdiv
    have hmod := (Nat.modEq_iff_dvd).mpr hdiv
    have hbound (i : ℕ) (hx : i∈J) : w.1*i < d :=
      (Nat.mul_le_mul hq.2 (mem_Ico.mp (mem_filter.mp hx).1).2.le).trans_lt hd
    change (w.1*j)%d=(w.1*l)%d at hmod
    rw [Nat.mod_eq_of_lt (hbound j hj),Nat.mod_eq_of_lt (hbound l hl)] at hmod
    exact Nat.eq_of_mul_eq_mul_left hq.1 hmod
  have hh := card_le_card_of_injOn f (fun j hj => (props j hj).1) hi
  have hcard : (Icc (-(H:ℤ)) H).card=2*H+1 := by rw [Int.card_Icc];omega
  simpa [forms,hcard,J] using hh

theorem total {p N M Q H : ℕ} (hc : ∀ d∈Icc 1 N,p.Coprime (4*d)) :
    (∑ j∈Ico 1 M,(flagged p j N Q H).card) ≤ Q*M^2+N*(Q*(2*H+1)) := by
  classical
  let s := Icc 1 N
  have tr : (∑ j∈Ico 1 M,(flagged p j N Q H).card) = ∑ d∈s,(hits p d M Q H).card := by
    simp only [flagged,hits,card_filter,s]
    exact sum_comm
  rw [tr]
  have he (d : ℕ) (hd : d∈s) : (hits p d M Q H).card≤(if d ≤ Q*M then M else 0)+Q*(2*H+1) := by
    by_cases h : d ≤ Q*M
    · rw [if_pos h]
      have hz : (hits p d M Q H).card≤(Ico 1 M).card := card_le_card (filter_subset ..)
      rw [Nat.card_Ico] at hz;omega
    · simpa [h] using unique (lt_of_not_ge h) (hc d hd)
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,←sum_filter]
  have hsub : s.filter (fun d => d ≤ Q*M)⊆Icc 1 (Q*M) := by
    intro d hd;exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
  have hsize := card_le_card hsub
  simp only [Nat.card_Icc,Nat.add_one_sub_one] at hsize
  simp only [sum_const,nsmul_eq_mul,s,Nat.card_Icc,Nat.add_one_sub_one]
  have hmul := Nat.mul_le_mul_right M hsize
  dsimp [s] at hmul
  nlinarith only [hmul]

#print axioms unique
#print axioms total
end
end Arxiv.«2501.03234».ThetaHorizontalArcAverage
