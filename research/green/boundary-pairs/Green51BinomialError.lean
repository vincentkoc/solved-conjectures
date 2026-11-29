import Green51SelectedOuterRows

/-! # A binomial approximation uniform in the size event -/

open scoped Pointwise

namespace Green51ProfileLaws
open Finset Green51HyperplaneRoots
open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]

theorem fixed_positive (large : 1<Fintype.card G) : 0<(fixedFamily G).card := by
  classical
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp large
  obtain ⟨v,hv⟩ := exists_ne (0:G)
  rw [pattern_card,card_pos]
  refine ⟨{0},mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro root
  rcases (hyperplane_recognition _).1 root with e|e
  · simp at e
  · have h := e.symm ▸ mem_univ v
    change v ∈ (0 : Finset G)+(0:Finset G) at h
    simp [hv] at h

theorem totals (q : ℕ) (sz : Fintype.card G=8*q) :
    (fixedFamily G).card ≤ (8*q-1)*3^(4*q) ∧
    (8*q-1)*3^(4*q) ≤ (fixedFamily G).card + (1+(8*q-1).choose 2*7^(2*q)) := by
  classical
  let K := range (8*q+1)
  have every : badRows G K=badPatterns G := by
    ext B
    have ct := B.card_le_univ
    have adm : B.card∈K := mem_range.mpr (by omega)
    simp [badRows,adm]
  have low := (histogram q sz K).1
  rw [every,←pattern_card] at low
  have bound := Nat.mul_le_mul_left (8*q-1) (weight_le (4*q) K)
  have high := (fixed_hyperplane q sz).1
  exact ⟨by omega,by omega⟩

theorem normalize {x y t u b : ℝ}
    (hp : 0<t) (ht : t≤u) (hx : 0≤x) (xt : x≤t) (xy : x≤y)
    (se : y≤x+b) (te : u≤t+b) :
    |x/t-y/u| ≤ b/u := by
  have up : 0<u := hp.trans_le ht
  have bpos : 0≤b := by linarith
  rw [abs_le]
  constructor
  · field_simp [hp.ne',up.ne']
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr ht), mul_le_mul_of_nonneg_left se hp.le]
  · field_simp [hp.ne',up.ne']
    nlinarith only [mul_le_mul_of_nonneg_left te hx, mul_le_mul_of_nonneg_right xt bpos,
      mul_le_mul_of_nonneg_right xy hp.le]

/-- For every size event the uniform exceptional-row law has the same exponentially
small error bound against the binomial law on point choices. -/
theorem distribution (q : ℕ) (sz : Fintype.card G=8*q) (K : Finset ℕ) :
    |((selected G K).card : ℝ)/(fixedFamily G).card - (weight (4*q) K : ℝ)/3^(4*q)| ≤
    (1+((8*q-1).choose 2 : ℝ)*7^(2*q)) / ((8*q-1:ℕ)* (3:ℝ)^(4*q)) := by
  classical
  rw [selected_card]
  have pos : 0<Fintype.card G := Fintype.card_pos
  have large : 1<Fintype.card G := by omega
  have dpos : 0<8*q-1 := by omega
  have total := totals q sz
  have h := histogram q sz K
  have within : (badRows G K).card ≤ (fixedFamily G).card := by
    rw [pattern_card]
    exact card_le_card (filter_subset ..)
  let d := 8*q-1
  have h₁ : (badRows G K).card ≤ d * weight (4*q) K := by dsimp [d]; omega
  have h₂ : d * weight (4*q) K ≤ (badRows G K).card + (1+d.choose 2*7^(2*q)) := by
    dsimp only [d]
    by_cases zero : 0∈K <;> simp only [zero,if_true,if_false] at h <;> omega
  have res := normalize (x := ((badRows G K).card : ℝ)) (t := ((fixedFamily G).card : ℝ))
    (u := (d:ℝ)*3^(4*q)) (y := (d:ℝ)*weight (4*q) K) (b := 1+(d.choose 2:ℝ)*7^(2*q))
    (by exact_mod_cast fixed_positive large) (by exact_mod_cast total.1) (by positivity)
    (by exact_mod_cast within) (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast total.2)
  have nz : (d:ℝ)≠0 := by exact_mod_cast dpos.ne'
  simpa only [mul_div_mul_left _ _ nz,d] using res

end Green51ProfileLaws

#print axioms Green51ProfileLaws.fixed_positive
#print axioms Green51ProfileLaws.totals
#print axioms Green51ProfileLaws.normalize
#print axioms Green51ProfileLaws.distribution
