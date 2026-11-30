import Green51GraphOutputOccupancy

/-! # Mean and variance of occupied outputs -/

open scoped Pointwise

open Finset
namespace Green51TypicalGraphDoubles
open scoped Classical
variable {I Y : Type*} [Fintype I] [Fintype Y] [DecidableEq Y]

noncomputable def image_center (q r : ℕ) : ℝ := (q:ℝ)*(1-(((q-1:ℕ):ℝ)/(q:ℝ))^r)

theorem complement_card (f : I → Y) : (univ.image f).card+(misses f).card=Fintype.card Y := by
  classical
  have comp : misses f=univ \ univ.image f := by ext y; simp [misses]
  rw [comp,card_sdiff_of_subset (subset_univ _)]
  have h := card_le_univ (univ.image f)
  simp at *
  omega

theorem occupied_mean (hq : 2 ≤ Fintype.card Y) :
    (∑ f : I → Y, ((univ.image f).card:ℝ)) =
      (Fintype.card Y:ℝ)^Fintype.card I * image_center (Fintype.card Y) (Fintype.card I) := by
  classical
  let q := Fintype.card Y
  let r := Fintype.card I
  have m : (∑ f : I → Y, ((misses f).card:ℝ))=(q:ℝ)*((q-1:ℕ):ℝ)^r := by
    exact_mod_cast (missing_mean (I:=I) (Y:=Y))
  have pos : (q:ℝ)≠0 := by exact_mod_cast (by dsimp [q];omega : q≠0)
  calc
    _ = ∑ f : I → Y, ((q:ℝ)-(misses f).card) := by
      apply sum_congr rfl
      intro f _
      have h : ((univ.image f).card:ℝ)+(misses f).card=q := by exact_mod_cast complement_card f
      linarith
    _ = _ := by
      rw [sum_sub_distrib,m]
      simp only [sum_const,card_univ,Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow]
      change (q:ℝ)^r*q-q*((q-1:ℕ):ℝ)^r=_*image_center q r
      rw [image_center,div_pow]
      field_simp
      <;> ring

theorem occupied_variance (hq : 2 ≤ Fintype.card Y) :
    (∑ f : I → Y, (((univ.image f).card:ℝ)-image_center (Fintype.card Y) (Fintype.card I))^2)
      ≤ (Fintype.card Y:ℝ)^Fintype.card I * Fintype.card Y := by
  classical
  let q := Fintype.card Y
  let r := Fintype.card I
  let w : ℝ := (q:ℝ)^r
  let h : ℝ := ((q-1:ℕ):ℝ)^r
  let j : ℝ := ((q-2:ℕ):ℝ)^r
  let c : ℝ := (q:ℝ)*h/w
  have hq' : 2 ≤ q := hq
  have wp : 0<w := by dsimp [w]; positivity
  have cq : c*w=q*h := by dsimp [c];field_simp
  have m : (∑ f : I → Y, ((misses f).card:ℝ))=q*h := by dsimp [h,r,q];exact_mod_cast (missing_mean (I:=I) (Y:=Y))
  have s : (∑ f : I → Y, ((misses f).card:ℝ)^2)=(q:ℝ)*(h+((q-1:ℕ):ℝ)*j) := by
    dsimp [h,j,r,q];exact_mod_cast (missing_second (I:=I) (Y:=Y))
  have negcov : w*j ≤ h^2 := by
    dsimp [w,j,h]
    rw [←mul_pow,pow_two,←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [Nat.cast_sub (by omega : 2≤q),Nat.cast_sub (by omega : 1≤q)]
    push_cast
    nlinarith
  have hj : h ≤ w := by dsimp [h,w];gcongr;exact_mod_cast Nat.sub_le q 1
  have jj : 0 ≤ j := by dsimp [j];positivity
  have base : (∑ f : I → Y, (((misses f).card:ℝ)-c)^2)=q*(h+((q-1:ℕ):ℝ)*j)-w*c^2 := by
    calc
      _ = ∑ f : I → Y, (((misses f).card:ℝ)^2-2*c*(misses f).card+c^2) :=
        sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,←mul_sum,m,s]
        simp only [sum_const,card_univ,Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow]
        change _+w*c^2=_
        rw [←cq]
        ring
  have eqc : image_center q r=(q:ℝ)-c := by
    dsimp [image_center,c,h,w]
    rw [div_pow];ring
  have replace_sum : (∑ f : I → Y, (((univ.image f).card:ℝ)-image_center q r)^2)=
      ∑ f : I → Y, (((misses f).card:ℝ)-c)^2 := by
    apply sum_congr rfl
    intro f _
    have ht : ((univ.image f).card:ℝ)+(misses f).card=q := by exact_mod_cast complement_card f
    rw [eqc,show ((univ.image f).card:ℝ)=(q:ℝ)-(misses f).card by linarith]
    ring
  change (∑ f : I → Y, (((univ.image f).card:ℝ)-image_center q r)^2) ≤ w*q
  rw [replace_sum,base,Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
  have cv : w*(w*c^2)=(q:ℝ)^2*h^2 := by linear_combination (w*c+(q:ℝ)*h)*cq
  have upper := mul_le_mul_of_nonneg_left negcov (sq_nonneg (q:ℝ))
  have hw := mul_le_mul_of_nonneg_left hj (show 0 ≤ w*(q:ℝ) by positivity)
  apply le_of_mul_le_mul_left (a:=w) _ wp
  nlinarith only [cv,upper,hw,mul_nonneg (show 0≤w*(q:ℝ) by positivity) jj]

end Green51TypicalGraphDoubles

#print axioms Green51TypicalGraphDoubles.image_center
#print axioms Green51TypicalGraphDoubles.complement_card
#print axioms Green51TypicalGraphDoubles.occupied_mean
#print axioms Green51TypicalGraphDoubles.occupied_variance
