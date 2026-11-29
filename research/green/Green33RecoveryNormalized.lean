import Green33RecoveryMatching
/-! Normalized counting estimates and density of high-degree labels. -/
open Finset
open scoped BigOperators
namespace Green33LiftRecovery
variable {V C G : Type*} [Fintype V] [DecidableEq V] [AddCommGroup G] [Fintype G] [DecidableEq G]

def frequent (R : Finset C) (E : C → Finset V) :=
  univ.filter fun a => Fintype.card V ≤ 2*(incident R E a).card

theorem degree_deficit (R : Finset C) (E : C → Finset V) (w : ℕ) (uniform : ∀ c∈R,(E c).card=w)
    (maximal : ∀ a,(incident R E a).card≤Fintype.card V) :
    (frequent R E)ᶜ.card*Fintype.card V+2*(w*R.card) ≤ 2*(Fintype.card V)^2 := by
  classical
  let k := Fintype.card V
  let A := frequent R E
  let deg (a : V) := (incident R E a).card
  have tot : ∑ a,deg a=w*R.card := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=(univ : Finset V)) (t:=R) (fun (a : V) c => a∈E c)
    change (∑ a,deg a)=_ at h
    calc
      _ = _ := h
      _ = ∑ _ ∈ R,w := by apply sum_congr rfl; intro c hc; simpa [bipartiteBelow] using uniform c hc
      _ = _ := by simp [Nat.mul_comm]
  have pt (a : V) : (if a∈Aᶜ then k else 0)+2*deg a ≤ 2*k := by
    split_ifs with h
    · have exc := mem_compl.mp h
      have lt : ¬ k≤2*deg a := fun le => exc (mem_filter.mpr ⟨mem_univ _,le⟩)
      omega
    · have upper := maximal a
      change deg a≤k at upper
      omega
  have h := sum_le_sum (s:=(univ : Finset V)) (fun a _ => pt a)
  simp only [sum_add_distrib,←mul_sum,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,tot,card_univ] at h
  change Aᶜ.card*k+2*(w*R.card)≤2*k^2
  nlinarith

theorem normalized_entropy (Q : Type*) [Fintype Q] [DecidableEq Q] [Zero Q]
    (P : Finset (V → G)) (R : Finset C) (E : C → Finset V) (b : C → G)
    (r e D : ℕ) (uniform : ∀ c∈R,(E c).card=r+1) (maximal : ∀ a,(incident R E a).card≤Fintype.card V)
    (overlap : ∀ a, ∀ c∈incident R E a,clash R E a c≤r*D)
    (viol : ∀ f∈P,(R.filter fun c => ∑ a ∈ E c,f a≠b c).card ≤ e)
    (pk : 0<Fintype.card V) (pp : P.Nonempty) {z : ℝ} (zp : 0<z) (zu : z≤1) :
    let k : ℝ := Fintype.card V
    let t := (1/(Fintype.card Q : ℝ))^r / 4
    Real.log P.card/k ≤
      (1/(Fintype.card Q : ℝ)+r*(D/k)/t^2)*(Real.log (Fintype.card G)-Real.log z) +
      (((frequent R E)ᶜ.card : ℝ)/k+2*(e/k^2)*(r+1)/t)*(-Real.log z) +
      Real.log (1+((Fintype.card G : ℝ)-1)*z) := by
  intro k t
  classical
  let A := frequent R E
  have kp : 0<k := by dsimp [k]; exact_mod_cast pk
  have qt : (0:ℝ)<Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have tp : 0<t := by dsimp [t]; positivity
  have deg (a : V) (ha : a∈A) : 2*(k*t) ≤ (incident R E a).card*(1/(Fintype.card Q : ℝ))^r := by
    have ok : k ≤ 2*((incident R E a).card : ℝ) := by dsimp [k]; exact_mod_cast (mem_filter.mp ha).2
    dsimp [t]
    nlinarith [mul_le_mul_of_nonneg_right ok (show 0 ≤ (1/(Fintype.card Q : ℝ))^r by positivity)]
  have bound := finite_entropy Q P R E b A r e uniform viol (k*t) (mul_pos kp tp) deg pp zp zu
  have cap : (∑ a ∈ A,∑ c ∈ incident R E a,(clash R E a c : ℝ)) ≤ k*k*(r*D) := by
    calc
      _ ≤ ∑ a ∈ A,∑ _ ∈ incident R E a, ((r:ℝ)*D) := sum_le_sum fun a _ => sum_le_sum fun c hc => by exact_mod_cast overlap a c hc
      _ ≤ ∑ _ ∈ A,k*(r*D) := by
        apply sum_le_sum
        intro a _
        simp only [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by dsimp [k]; exact_mod_cast maximal a) (by positivity)
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul,mul_assoc]
        exact mul_le_mul_of_nonneg_right (by dsimp [k]; exact_mod_cast card_le_univ A) (by positivity)
  have coeff : 0 ≤ Real.log (Fintype.card G)-Real.log z := by
    have kg : (1:ℝ)≤Fintype.card G := by exact_mod_cast Fintype.card_pos (α:=G)
    linarith [Real.log_nonneg kg,Real.log_nonpos zp.le zu]
  have cc := add_le_add_right (div_le_div_of_nonneg_right cap (sq_nonneg (k*t))) (k/(Fintype.card Q : ℝ))
  apply (div_le_iff₀ kp).mpr
  apply bound.trans
  apply le_trans (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_right cc coeff) _) _)
  change _ ≤ _*k
  apply le_of_eq
  dsimp only [k,A] at kp ⊢
  field_simp [ne_of_gt kp,ne_of_gt tp,ne_of_gt qt]
#print axioms degree_deficit
#print axioms normalized_entropy
end Green33LiftRecovery
