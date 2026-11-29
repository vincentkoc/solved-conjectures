import Green51ScaledLevelMass

/-! # Averages of probabilities over moving finite samples -/

open scoped Pointwise

open Finset Filter Real
open scoped Classical Topology
namespace Green51BalancedOmissions

theorem uniform_selected_error {ι : ℕ → Type*} [∀ n,Nonempty (ι n)] (A : ∀ n,Finset (ι n))
    (p : ∀ n,ι n → ℝ) {a : ℝ} (non : ∀ᶠ n in atTop,(A n).Nonempty)
    (choices : ∀ x : ∀ n,ι n,(∀ᶠ n in atTop,x n∈A n) → Tendsto (fun n => p n (x n)) atTop (𝓝 a))
    {ε : ℝ} (ep : 0 < ε) : ∀ᶠ n in atTop,∀ i∈A n,|p n i-a| < ε := by
  classical
  have choose' (n : ℕ) : ∃ i : ι n,(A n).Nonempty → i∈A n ∧ ∀ j∈A n,|p n j-a| ≤ |p n i-a| := by
    by_cases h : (A n).Nonempty
    · obtain ⟨i,hi,hm⟩ := (A n).exists_max_image (fun j => |p n j-a|) h
      exact ⟨i,fun _ => ⟨hi,hm⟩⟩
    · exact ⟨Classical.choice inferInstance,fun hn => (h hn).elim⟩
  choose i hi using choose'
  have h := (Metric.tendsto_nhds.mp (choices i (non.mono fun n hn => (hi n hn).1))) ε ep
  filter_upwards [non,h] with n hn he
  exact fun j hj => ((hi n hn).2 j hj).trans_lt (by rwa [Real.dist_eq] at he)

theorem selected_sample_average {ι : ℕ → Type*} [∀ n,Nonempty (ι n)] (A : ∀ n,Finset (ι n))
    (p : ∀ n,ι n → ℝ) {a : ℝ} (non : ∀ᶠ n in atTop,(A n).Nonempty)
    (choices : ∀ x : ∀ n,ι n,(∀ᶠ n in atTop,x n∈A n) → Tendsto (fun n => p n (x n)) atTop (𝓝 a)) :
    Tendsto (fun n => (∑ i∈A n,p n i)/((A n).card:ℝ)) atTop (𝓝 a) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [non,uniform_selected_error A p non choices (half_pos ep)] with n hn good
  have cp : 0 < ((A n).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  have bound := (Finset.abs_sum_le_sum_abs (fun i => p n i-a) (A n)).trans
    (Finset.sum_le_sum fun i hi => (good i hi).le)
  rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at bound
  rw [Real.dist_eq,show (∑ i∈A n,p n i)/((A n).card:ℝ)-a=((∑ i∈A n,p n i)-(A n).card*a)/(A n).card by field_simp,
    abs_div,abs_of_pos cp]
  apply lt_of_le_of_lt (b:=ε/2) _ (half_lt_self ep)
  rw [div_le_iff₀ cp,mul_comm (ε/2)]
  exact bound

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.uniform_selected_error
#print axioms Green51BalancedOmissions.selected_sample_average
