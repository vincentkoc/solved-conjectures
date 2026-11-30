import Green51SubsetExchangeAverages

/-! # Conditional mean-square cost of adjoining one point -/

open scoped Pointwise

open Finset
namespace Green51UniformSliceConcentration
open scoped Classical BigOperators
variable {ι : Type*} [DecidableEq ι]

theorem scatter_identity (S : Finset ι) (f : ι→ℝ) (a : ℝ) :
    (∑ x∈S, (f x-a)^2)=(∑ x∈S,(f x)^2)-2*(∑ x∈S,f x)*a+S.card*a^2 := by
  simp_rw [sub_sq]
  simp [sum_add_distrib,sum_sub_distrib,sum_mul,mul_sum,mul_assoc,mul_comm,mul_left_comm]

theorem mean_square_bound (S : Finset ι) (live : S.Nonempty) (f : ι→ℝ) {L : ℝ} (pos : 0≤L)
    (diff : ∀ x∈S,∀ y∈S, |f x-f y|≤L) :
    (∑ x∈S,(f x)^2)/S.card≤((∑ x∈S,f x)/S.card)^2+L^2 := by
  obtain ⟨a,ha⟩ := live
  have d : (0:ℝ)<S.card := by exact_mod_cast card_pos.mpr ⟨a,ha⟩
  have each (x : ι) (hx : x∈S) : (f x-f a)^2≤L^2 := by
    have main := diff x hx a ha
    nlinarith [sq_abs (f x-f a),mul_self_le_mul_self (abs_nonneg (f x-f a)) main]
  have tot := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,scatter_identity] at tot
  have avg : (∑ x∈S,(f x)^2)/S.card≤L^2+2*((∑ x∈S,f x)/S.card)*f a-(f a)^2 := by
    apply (div_le_iff₀ d).mpr
    field_simp [ne_of_gt d]
    nlinarith only [tot]
  nlinarith only [avg,sq_nonneg ((∑ x∈S,f x)/S.card-f a)]

theorem step_square (E : Finset ι) {k : ℕ} (room : k<E.card) (w : Finset ι→ℝ) {L : ℝ}
    (pos : 0≤L) (dif : swap_bound E (k+1) w L) (A : Finset ι) (hA : A∈E.powersetCard k) :
    completion E (fun B => (w B)^2) A≤(completion E w A)^2+L^2 := by
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp hA
  have live : (E\A).Nonempty := by
    rw [←card_pos,card_sdiff_of_subset sub,eq];omega
  exact mean_square_bound (E\A) live (fun x => w (insert x A)) pos (dif A sub (by omega))

end Green51UniformSliceConcentration

#print axioms Green51UniformSliceConcentration.scatter_identity
#print axioms Green51UniformSliceConcentration.mean_square_bound
#print axioms Green51UniformSliceConcentration.step_square
