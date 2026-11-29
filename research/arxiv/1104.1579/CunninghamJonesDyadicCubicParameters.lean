import CunninghamJonesFourthOrderFamily

/-! Jones's cubic coefficients along the prescribed dyadic parameters. -/
namespace CunninghamChain.JonesShiftedFour

def cubicParameter (t : ℕ) : Prop := 3 ≤ t ∧ Odd t ∧ ∃ u : ℕ, 1<u ∧ cubic u=jonesConstant t

theorem cubic_parameter_equation {t : ℕ} (ht : cubicParameter t) :
    ∃ x : ℕ, 5 ≤ x ∧ x^3+6*x=9*2^(t+1)+11 := by
  obtain ⟨_,odd,u,hu,h⟩ := ht
  have d : 3∣2^t+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have he := Nat.div_mul_cancel d
  have ce : 3*cubic u=2*(2^t+1) := by rw [h]; unfold jonesConstant; omega
  refine ⟨3*u-1,by omega,?_⟩
  obtain ⟨z,uz⟩ := Nat.exists_eq_add_of_le (show 1 ≤ u by omega)
  subst u
  simp only [cubic,Nat.add_sub_cancel_left] at ce
  have sub : 3*(1+z)-1=2+3*z := by omega
  rw [sub,pow_succ 2 t]
  nlinarith only [ce]

private theorem scale {s x y : ℕ} (hs : 1<s) (hx : 5 ≤ x)
    (eq : y^3+6*y+11*s^3=s^3*(x^3+6*x)+11) : x<2*s := by
  have st : s^2 ≥ 4 := by nlinarith [Nat.mul_self_le_mul_self (show 2 ≤ s by omega)]
  have sl : s^3 ≥ 4*s := by nlinarith only [Nat.mul_le_mul_left s st]
  have cross : 11*s^3 + 6*s*x < 6*s^3*x+11 := by
    have a := Nat.mul_le_mul_left (s^3*2) hx
    have b := Nat.mul_le_mul_right x sl
    nlinarith only [a,b,show 0<s^3 by positivity,hx,Nat.mul_le_mul_left (s^3) hx]
  have below : s*x<y := by
    by_contra! ge
    have := Nat.pow_le_pow_left ge 3
    nlinarith only [eq,ge,this,cross]
  have upper : (s*x+1)^3 ≤ y^3 := Nat.pow_le_pow_left below 3
  by_contra! ge
  have a := Nat.mul_le_mul_left (3*s^2*x) ge
  nlinarith only [a,eq,upper,show 0<s^3 by positivity,show 0 ≤ s*x by omega,show 0 ≤ s^2*x^2 by omega,Nat.zero_le y]

/-- In each residue class modulo three the next cubic parameter lies beyond twice the first. -/
theorem cubic_parameter_gap {t t' : ℕ} (h : cubicParameter t) (h' : cubicParameter t')
    (lt : t<t') (res : t%3=t'%3) : 2*t+1<t' := by
  obtain ⟨x,hx,ex⟩ := cubic_parameter_equation h
  obtain ⟨y,_,ey⟩ := cubic_parameter_equation h'
  let s := 2^((t'-t)/3)
  have hs : 1<s := Nat.one_lt_pow (by omega) (by decide)
  have pow : s^3*2^(t+1) = 2^(t'+1) := by
    dsimp [s]
    rw [←pow_mul,←pow_add]
    congr 1
    omega
  have rel : y^3+6*y+11*s^3=s^3*(x^3+6*x)+11 := by
    rw [ex,ey,←pow]
    ring
  have bound := scale hs hx rel
  have next : (x+1)^3 ≤ (2*s)^3 := Nat.pow_le_pow_left bound 3
  have exp : 2^(t+1)<s^3 := by nlinarith only [ex,next,Nat.zero_le x,sq_nonneg (x:ℤ)]
  dsimp [s] at exp
  rw [←pow_mul] at exp
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp exp
  omega

open Finset
open scoped Classical

/-- Across all three residue classes the cubic family meets at most three
prescribed parameters per dyadic interval. -/
theorem cubic_parameter_count (N : ℕ) :
    ((range (N+1)).filter cubicParameter).card ≤ 3*(N.log2+1) := by
  let S := (range (N+1)).filter cubicParameter
  let f := fun t : ℕ => (t%3,t.log2)
  have mem {t : ℕ} (h : t ∈ S) : t ≤ N ∧ cubicParameter t := by
    simpa only [S,mem_filter,mem_range,Nat.lt_succ_iff] using h
  have strict {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (lt : a<b) (same : a%3=b%3) :
      a.log2 < b.log2 := by
    have gap := cubic_parameter_gap (mem ha).2 (mem hb).2 lt same
    have pa := (mem ha).2.1
    apply (Nat.le_log2 (by omega : b≠0)).mpr
    rw [pow_succ]
    have := Nat.log2_self_le (by omega : a≠0)
    omega
  have inj : Set.InjOn f (S:Set ℕ) := by
    intro a ha b hb eq
    have residue : a%3=b%3 := congrArg Prod.fst eq
    have logs : a.log2=b.log2 := congrArg Prod.snd eq
    rcases lt_trichotomy a b with lt|same|gt
    · exact False.elim ((strict ha hb lt residue).ne logs)
    · exact same
    · exact False.elim ((strict hb ha gt residue.symm).ne logs.symm)
  have maps : Set.MapsTo f (S:Set ℕ) ((range 3 ×ˢ range (N.log2+1)):Finset (ℕ×ℕ)) := by
    intro t ht
    apply mem_product.mpr
    refine ⟨mem_range.mpr (show t%3<3 by omega),mem_range.mpr ?_⟩
    change t.log2<N.log2+1
    rw [Nat.lt_succ_iff,Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right (mem ht).1
  have bound := Finset.card_le_card_of_injOn f maps inj
  simpa only [card_product,card_range] using bound

#print axioms cubic_parameter_equation
#print axioms cubic_parameter_count

#print axioms cubic_parameter_gap
end CunninghamChain.JonesShiftedFour
