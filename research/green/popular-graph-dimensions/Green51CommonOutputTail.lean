import Green51RepeatedHitMass
import Green51CommonBinConcentration

/-! # Probability of having too few common output labels -/

open scoped Pointwise

open Finset
namespace Green51PopularGraphDimensions
open scoped Classical
variable {Y J I : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype J] [Fintype I]

noncomputable def rare_words (J I Y : Type*) [Fintype J] [Fintype I] [Fintype Y] [DecidableEq Y] (b m : ℕ) :
    Finset (J→I→Y) := univ.filter fun w => 2^(b+1)*(common_bins w).card<2^m

noncomputable def mean_common (q d h : ℕ) : ℝ := (q:ℝ)*((q^d-(q-1)^d)^h:ℕ)/(q^d:ℝ)^h

set_option maxHeartbeats 900000 in
theorem common_lower_tail :
    let μ := mean_common (Fintype.card Y) (Fintype.card I) (Fintype.card J)
    ((univ.filter fun w : J→I→Y => ((common_bins w).card:ℝ)<μ/2).card:ℝ)*μ≤
      4*Fintype.card (J→I→Y) := by
  classical
  letI : DecidableEq (J→I→Y) := fun a b => Classical.propDecidable (a=b)
  let N := Fintype.card (J→I→Y)
  let q := Fintype.card Y
  let d := Fintype.card I
  let h := Fintype.card J
  let C := (q^d-(q-1)^d)^h
  let p := (C:ℝ)/N
  let A : Y→Finset (J→I→Y) := fun y => repeated_hits J I {y}
  have np : (0:ℝ)<N := by dsimp [N];exact_mod_cast Fintype.card_pos
  have size : N=(q^d)^h := by simp [N,q,d,h,Fintype.card_fun]
  have one (z : Y) : ((A z).card:ℝ)=N*p := by
    change ((repeated_hits J I {z}).card:ℝ)=N*((C:ℝ)/N)
    rw [one_repeated_count]
    change (C:ℝ)=N*((C:ℝ)/N)
    field_simp
  have two (a b : Y) (ne : a≠b) : ((A a∩A b).card:ℝ)≤N*p^2 := by
    have eq : A a∩A b=repeated_hits J I {a,b} := by ext f;simp [A,repeated_hits,Finset.insert_subset_iff]
    have lim := two_repeated_count (I:=I) (J:=J) ne
    change _*(q^d)^h≤C^2 at lim
    rw [←size] at lim
    rw [eq]
    have v : ((repeated_hits J I {a,b}).card:ℝ)*N≤(C:ℝ)^2 := by exact_mod_cast lim
    apply le_of_mul_le_mul_right (a:=(N:ℝ)) _ np
    apply v.trans_eq
    dsimp only [p];field_simp
  have bound := lower_fraction A (show 0≤p by dsimp [p];positivity) one two
  have load_eq (f : J→I→Y) : load_count A f=((common_bins f).card:ℝ) := by
    simp [load_count,A,repeated_hits]
  have mu : mean_common q d h=(q:ℝ)*p := by dsimp [mean_common,p,C];rw [size];push_cast;ring
  dsimp only at bound ⊢
  simp_rw [load_eq] at bound
  change ((univ.filter fun w : J→I→Y => ((common_bins w).card:ℝ)< mean_common q d h/2).card:ℝ)*mean_common q d h≤_
  rw [mu]
  exact bound

theorem dyadic_common_tail (m j d : ℕ) (hy : Fintype.card Y=2^m) (hj : Fintype.card J=2^j) (hi : Fintype.card I=d)
    (dp : 0<d) (fit : 2^m≤2*2^j*d) :
    let b := (j+2)*2^j
    let W := (J→I→Y)
    (2:ℝ)^m*((rare_words J I Y b m).card:ℝ)
      ≤4*(2:ℝ)^b*Fintype.card W := by
  classical
  dsimp only
  let b := (j+2)*2^j
  let H := 2^j
  let q := 2^m
  let μ := mean_common q d H
  let Bad := rare_words J I Y b m
  let Low := univ.filter fun f : J→I→Y => ((common_bins f).card:ℝ)<μ/2
  have low := common_lower_tail (Y:=Y) (J:=J) (I:=I)
  dsimp only at low
  rw [hy,hj,hi] at low
  change (Low.card:ℝ)*μ≤_ at low
  have cap := block_budget j m d dp fit
  change (q^d)^H≤2^b*(q^d-(q-1)^d)^H at cap
  have mean : (q:ℝ)≤(2:ℝ)^b*μ := by
    have r : ((q:ℝ)^d)^H ≤ (2:ℝ)^b*(((q^d-(q-1)^d)^H:ℕ):ℝ) := by exact_mod_cast cap
    dsimp only [μ,mean_common]
    rw [←mul_div_assoc,le_div_iff₀ (by dsimp [q];positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) q)]
  have sub : Bad⊆Low := by
    intro f hf
    have h := (mem_filter.mp hf).2
    change 2^(b+1)*(common_bins f).card<q at h
    have real : (2:ℝ)^(b+1)*((common_bins f).card:ℝ)<(q:ℝ) := by exact_mod_cast h
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    change ((common_bins f).card:ℝ)<μ/2
    rw [pow_succ] at real
    apply lt_of_mul_lt_mul_left (a:=((2:ℝ)^b)) (by linarith only [mean,real]) (by positivity)
  have ct : (Bad.card:ℝ)≤(Low.card:ℝ) := by exact_mod_cast card_le_card sub
  change (2:ℝ)^m*Bad.card≤_
  rw [show (2:ℝ)^m=(q:ℝ) by dsimp [q];push_cast;rfl]
  have μp : 0≤μ := by dsimp [μ,mean_common];positivity
  nlinarith only [mul_le_mul_of_nonneg_right mean (Nat.cast_nonneg (α:=ℝ) Bad.card),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ct μp) (show 0≤(2:ℝ)^b by positivity),
    mul_le_mul_of_nonneg_left low (show 0≤(2:ℝ)^b by positivity)]

theorem dyadic_common_tail_nat (m j d : ℕ) (hy : Fintype.card Y=2^m) (hj : Fintype.card J=2^j) (hi : Fintype.card I=d)
    (dp : 0<d) (fit : 2^m≤2*2^j*d) :
    2^m*(rare_words J I Y ((j+2)*2^j) m).card≤4*2^((j+2)*2^j)*Fintype.card (J→I→Y) := by
  have raw := dyadic_common_tail m j d hy hj hi dp fit
  dsimp only at raw
  exact_mod_cast raw

end Green51PopularGraphDimensions

#print axioms Green51PopularGraphDimensions.rare_words
#print axioms Green51PopularGraphDimensions.mean_common
#print axioms Green51PopularGraphDimensions.common_lower_tail
#print axioms Green51PopularGraphDimensions.dyadic_common_tail
#print axioms Green51PopularGraphDimensions.dyadic_common_tail_nat
