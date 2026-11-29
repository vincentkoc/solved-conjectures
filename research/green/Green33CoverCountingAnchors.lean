import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! A common list of anchors that covers the ambient space while sparing a residual set. -/
open Finset
open scoped BigOperators
namespace Green33CoverCounting
variable {G V : Type*} [Fintype G] [Fintype V] [DecidableEq V] [Nonempty V]

def untouched (t : ℕ) (H : G → Finset V) (p : Fin t → V) : Finset G :=
  univ.filter fun x => ∀ j, p j ∉ H x

private noncomputable def rate (E : Finset V) : ℝ := E.card / (Fintype.card V : ℝ)

omit [DecidableEq V] in
private theorem rate_range (E : Finset V) : 0 ≤ rate E ∧ rate E ≤ 1 := by
  have pos : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  exact ⟨div_nonneg (Nat.cast_nonneg _) pos.le,(div_le_one pos).mpr (by exact_mod_cast card_le_univ E)⟩

private theorem mean_untouched (t : ℕ) (E : Finset V) :
    (𝔼 p : Fin t → V, if ∀ j, p j∉E then (1:ℝ) else 0) = (1-rate E)^t := by
  classical
  let w (j : Fin t) (v : V) : ℝ := if v∈Eᶜ then 1 else 0
  have factor (p : Fin t → V) : (if ∀ j, p j∉E then (1:ℝ) else 0) = ∏ j,w j (p j) := by
    by_cases h : ∀ j,p j∉E
    · simp [h,w]
    · rw [if_neg h,eq_comm]
      obtain ⟨j,hj⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ j) (if_neg (fun inE => hj (mem_compl.mp inE)))
  have prodmean : (∑ p : Fin t → V, ∏ j,w j (p j)) = ∏ j, ∑ v,w j v := by
    simpa using sum_prod_piFinset (univ : Finset V) w
  have single (j : Fin t) : (∑ v,w j v) = (Eᶜ.card:ℝ) := by
    simp only [w,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const, nsmul_eq_mul,mul_one]
  have kpos : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have fr : (Eᶜ.card:ℝ)/(Fintype.card V : ℝ) = 1-rate E := by
    rw [card_compl,Nat.cast_sub (card_le_univ E),sub_div,div_self kpos.ne']
    rfl
  simp_rw [factor]
  rw [Fintype.expect_eq_sum_div_card,prodmean]
  simp only [single,prod_const,card_univ,Fintype.card_fin,Fintype.card_fun,Nat.cast_pow,←div_pow,fr]

private theorem hit_bound (p : ℝ) (hp : 0 ≤ p) (pu : p ≤ 1) (t : ℕ) :
    1-(1-p)^t ≤ t*p := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (sub_nonneg.mpr pu) (by linarith) : (1-p)^t≤1) hp]

/-- A single sample simultaneously bounds the untouched fraction of the ambient
space and the hit fraction of the specified residual, normalized by the alphabet size. -/
theorem anchor_selection [Nonempty G] [DecidableEq G] (H : G → Finset V) (R E : Finset G)
    (θ : ℝ) (hu : θ≤1) (freq : ∀ x∉E, θ ≤ (H x).card / (Fintype.card V : ℝ)) (t : ℕ) :
    ∃ p : Fin t → V, ((untouched t H p).card : ℝ)/Fintype.card G +
      ((R\untouched t H p).card : ℝ)/Fintype.card V ≤
      (E.card : ℝ)/Fintype.card G + (1-θ)^t +
        t*(∑ x∈R,((H x).card : ℝ))/(Fintype.card V : ℝ)^2 := by
  classical
  let I (p : Fin t → V) (x : G) : ℝ := if ∀ j,p j∉H x then 1 else 0
  have mn (x : G) : (𝔼 p : Fin t → V, I p x) = (1-rate (H x))^t := mean_untouched t (H x)
  have ambient (p : Fin t → V) : ((untouched t H p).card : ℝ)=∑ x,I p x := by
    simp only [untouched,I,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have residual (p : Fin t → V) : ((R\untouched t H p).card : ℝ)=∑ x ∈ R,(1-I p x) := by
    rw [sdiff_eq_filter]
    simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    apply sum_congr rfl
    intro x _
    by_cases h : ∀ j,p j∉H x <;> simp [untouched,I,h]
  have bound₁ : (∑ x, (1-rate (H x))^t) ≤ E.card+(Fintype.card G : ℝ)*(1-θ)^t := by
    calc
      _ ≤ ∑ x : G, ((if x∈E then (1:ℝ) else 0) + (1-θ)^t) := sum_le_sum fun x _ => by
        by_cases hx : x∈E
        · rw [if_pos hx]
          exact (pow_le_one₀ (by linarith [(rate_range (H x)).2]) (by linarith [(rate_range (H x)).1])).trans (le_add_of_nonneg_right (pow_nonneg (sub_nonneg.mpr hu) _))
        · rw [if_neg hx,zero_add]
          exact pow_le_pow_left₀ (sub_nonneg.mpr (rate_range (H x)).2) (sub_le_sub_left (freq x hx) _) t
      _ = _ := by rw [sum_add_distrib,←sum_filter]; simp
  have bound₂ : (∑ x∈R,(1-(1-rate (H x))^t)) ≤ t*(∑ x∈R,((H x).card : ℝ))/(Fintype.card V : ℝ) := by
    calc
      _ ≤ ∑ x∈R,(t:ℝ)*rate (H x) := sum_le_sum fun x _ => hit_bound _ (rate_range _).1 (rate_range _).2 t
      _ = _ := by simp only [rate,←mul_sum,sum_div,mul_div_assoc]
  have kpos : 0<(Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  have npos : 0<(Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  let cost (p : Fin t → V) := ((untouched t H p).card : ℝ)/Fintype.card G + ((R\untouched t H p).card : ℝ)/Fintype.card V
  obtain ⟨p,_,best⟩ := exists_le_of_expect_le (f:=cost) (univ_nonempty (α:=Fin t→V)) (le_refl _)
  refine ⟨p,best.trans ?_⟩
  simp only [cost,ambient,residual,expect_add_distrib,←expect_div,expect_sum_comm,expect_sub_distrib,Fintype.expect_const,mn]
  have av := add_le_add (div_le_div_of_nonneg_right bound₁ npos.le) (div_le_div_of_nonneg_right bound₂ kpos.le)
  simpa [add_div,mul_div_cancel_left₀ _ npos.ne',div_div,←sq,mul_comm] using av

#print axioms anchor_selection
end Green33CoverCounting
