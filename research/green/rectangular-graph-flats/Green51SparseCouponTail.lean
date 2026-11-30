import Green51IndependentCoupons

/-! # A uniform missing-label probability at mean at most one -/

open scoped Pointwise

open Finset
namespace Green51RectangularGraphFlats
open scoped Classical
variable {I A L : Type*} [Fintype I] [Fintype A] [DecidableEq L]

theorem avoid_quarter {a r j : ℕ} (ap : 0<a) (ra : r≤a) (budget : (j*2)*(a-r)≤a) :
    a^(j*2) ≤ 4*r^(j*2) := by
  have pos : (0:ℝ)<a := by exact_mod_cast ap
  have low : 0≤(r:ℝ)/a := by positivity
  have real : ((j:ℝ)*2)*((a:ℝ)-r)≤a := by
    have h : ((j:ℝ)*2)*((a-r:ℕ):ℝ)≤a := by exact_mod_cast budget
    rwa [Nat.cast_sub ra] at h
  have bern := one_add_mul_sub_le_pow (a:=(r:ℝ)/a) (by linarith : -1≤(r:ℝ)/a) j
  have gap : (1/2:ℝ)≤1+(j:ℝ)*((r:ℝ)/a-1) := by
    apply le_of_mul_le_mul_right (a:=(a:ℝ)) _ pos
    field_simp
    nlinarith only [real]
  have h := gap.trans bern
  rw [div_pow,le_div_iff₀ (pow_pos pos j)] at h
  have sq := pow_le_pow_left₀ (by positivity : 0≤(1/2:ℝ)*(a:ℝ)^j) h 2
  have out : (a:ℝ)^(j*2)≤4*(r:ℝ)^(j*2) := by rw [pow_mul,pow_mul];nlinarith only [sq]
  exact_mod_cast out

theorem individual_count (g : A→L) (z : L) :
    (without_label g z).card+(univ.filter fun a => g a=z).card=Fintype.card A := by
  classical
  simpa [without_label,Nat.add_comm] using (card_filter_add_card_filter_not (s:=(univ:Finset A)) (p:=fun a => g a=z))

theorem distinct_coupons (g : A→L) (T : Finset L) (j : ℕ) (even : Fintype.card I=j*2)
    (ap : 0<Fintype.card A) (budget : ∀ z∈T, Fintype.card I*(univ.filter fun a => g a=z).card≤Fintype.card A) :
    4^T.card*(hits I g T).card ≤ 3^T.card*Fintype.card A^Fintype.card I := by
  apply coupon_product g T 3 4 ap
  intro z hz
  have h := individual_count g z
  have b := budget z hz
  rw [even] at b ⊢
  have sub : Fintype.card A-(without_label g z).card=(univ.filter fun a => g a=z).card := by omega
  have few := avoid_quarter ap (card_le_univ (without_label g z)) (j:=j) (sub ▸ b)
  omega

theorem sparse_coupons (g : A→L) (T : Finset L) (j : ℕ) (four : Fintype.card I=j*4)
    (ap : 0<Fintype.card A) (budget : ∀ z∈T, Fintype.card I*(univ.filter fun a => g a=z).card≤2*Fintype.card A) :
    16^T.card*(hits I g T).card ≤ 15^T.card*Fintype.card A^Fintype.card I := by
  apply coupon_product g T 15 16 ap
  intro z hz
  let a := Fintype.card A
  let r := (without_label g z).card
  have h := individual_count g z
  have b := budget z hz
  rw [four] at b ⊢
  have eq : a-r=(univ.filter fun a => g a=z).card := by dsimp [a,r];omega
  have mid : (j*2)*(a-r)≤a := by rw [eq];dsimp [a];nlinarith only [b]
  have x := avoid_quarter ap (card_le_univ (without_label g z)) (j:=j) mid
  have xx := Nat.pow_le_pow_left x 2
  change 16*(a^(j*4)-r^(j*4))≤15*a^(j*4)
  have rs : r^(j*4)≤a^(j*4) := Nat.pow_le_pow_left (card_le_univ _) _
  have y : a^(j*4)≤16*r^(j*4) := by
    rw [show j*4=(j*2)*2 by omega,pow_mul a (j*2) 2,pow_mul r (j*2) 2]
    change (a^(j*2))^2 ≤ (4*r^(j*2))^2 at xx
    nlinarith only [xx]
  omega

end Green51RectangularGraphFlats

#print axioms Green51RectangularGraphFlats.avoid_quarter
#print axioms Green51RectangularGraphFlats.individual_count
#print axioms Green51RectangularGraphFlats.distinct_coupons
#print axioms Green51RectangularGraphFlats.sparse_coupons
