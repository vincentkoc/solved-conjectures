import ThetaSubtractiveStates

/-! A divisor-hyperbola bound for the fixed prime subtractive-state count. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaPrimeSubtractiveCount
open ThetaSubtractiveStates

abbrev Slot := Σ _ : ℕ × ℕ, ℕ × (Bool × Bool)
def slots (p : ℕ) : Finset Slot :=
  (Icc 1 p.sqrt ×ˢ Icc 1 p.sqrt).sigma fun z => range (p/(z.1*z.2)+1) ×ˢ univ

def encode (z : Node) : Slot := let ((a,b),(c,d)) := z
  ⟨(min a c,min b d),(max a c / min b d,decide (a ≤ c),decide (b ≤ d))⟩

private lemma min_max (a c : ℕ) : min a c * max a c = c*a := by
  rcases le_total a c with h|h
  · rw [min_eq_left h,max_eq_right h,mul_comm]
  · rw [min_eq_right h,max_eq_left h]

private lemma min_info {p a b c d : ℕ} (hz : ((a,b),(c,d)) ∈ states p) :
    0 < min a c ∧ 0 < min b d ∧ min a c ≤ p.sqrt ∧ min b d ≤ p.sqrt ∧
    min a c*max a c+min b d*max b d=p := by
  obtain ⟨ha,hb,hc,hd,he⟩ := mem_states.mp hz
  have hs (x y : ℕ) : min x y * min x y ≤ y*x :=
    (Nat.mul_le_mul_left _ (min_le_max (a:=x) (b:=y))).trans_eq (min_max x y)
  exact ⟨lt_min ha hc,lt_min hb hd,Nat.le_sqrt.mpr ((hs a c).trans (by omega)),
    Nat.le_sqrt.mpr ((hs b d).trans (by omega)),by simpa only [min_max] using he⟩

private lemma encode_mem {p : ℕ} {z : Node} (hz : z ∈ states p) : encode z ∈ slots p := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := z
  obtain ⟨hi,hj,hi',hj',he⟩ := min_info hz
  let i := min a c
  let j := min b d
  let x := max a c
  have hq : x/j ≤ p/(i*j) := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos hi hj)).mpr
    have h := Nat.mul_le_mul_left i (Nat.div_mul_le_self x j)
    change x/j*(i*j) ≤ p
    change i*x+j*max b d=p at he
    nlinarith only [h,he,Nat.zero_le (j*max b d)]
  exact mem_sigma.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hi,hi'⟩,mem_Icc.mpr ⟨hj,hj'⟩⟩,
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hq),mem_univ _⟩⟩

private lemma divide_unique {p i j x y u v : ℕ} (hp : p.Prime) (hi : 0 < i) (hj : 0 < j)
    (hx : 0 < x) (hy : 0 < y) (h : i*x+j*y=p) (h' : i*u+j*v=p) (hdiv : x/j=u/j) : x=u ∧ y=v := by
  have hgp : i.gcd j ∣ p := h ▸ dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left i j) x)
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right i j) y)
  have hsmall : i < p := by
    have h₁ := Nat.le_mul_of_pos_right i hx
    have h₂ := Nat.mul_pos hj hy
    omega
  have hg : i.gcd j=1 := (Nat.dvd_prime hp).mp hgp |>.resolve_right (by
    have hh := Nat.le_of_dvd hi (Nat.gcd_dvd_left i j)
    omega)
  have hmod : i*x ≡ i*u [MOD j] := by
    have e := congrArg (·%j) (h.trans h'.symm)
    change (i*x)%j = (i*u)%j
    simpa [Nat.add_mod] using e
  have hxu := Nat.ModEq.cancel_left_of_coprime (Nat.gcd_comm i j ▸ hg : j.gcd i=1) hmod
  change x%j=u%j at hxu
  have hx' := Nat.mod_add_div x j
  rw [hxu,hdiv,Nat.mod_add_div] at hx'
  subst u
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hj (by omega)⟩

private lemma unsort {a c a' c' : ℕ} (hm : min a c=min a' c') (hM : max a c=max a' c')
    (ht : decide (a ≤ c)=decide (a' ≤ c')) : a=a' ∧ c=c' := by
  by_cases h₁ : a ≤ c
  · have h₂ : a' ≤ c' := by simpa [h₁] using ht
    exact ⟨by simpa only [min_eq_left h₁,min_eq_left h₂] using hm,
      by simpa only [max_eq_right h₁,max_eq_right h₂] using hM⟩
  · have h₂ : ¬a' ≤ c' := by simpa [h₁] using ht
    exact ⟨by simpa only [max_eq_left (le_of_not_ge h₁),max_eq_left (le_of_not_ge h₂)] using hM,
      by simpa only [min_eq_right (le_of_not_ge h₁),min_eq_right (le_of_not_ge h₂)] using hm⟩

theorem injection {p : ℕ} (hp : p.Prime) : Set.InjOn encode (states p) := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hz ⟨⟨a',b'⟩,⟨c',d'⟩⟩ hz' he
  obtain ⟨hi,hj,_,_,h⟩ := min_info hz
  obtain ⟨_,_,_,_,h'⟩ := min_info hz'
  have ei : min a c=min a' c' := congrArg (fun z : Slot => z.1.1) he
  have ej : min b d=min b' d' := congrArg (fun z : Slot => z.1.2) he
  have eq : max a c/min b d=max a' c'/min b' d' := congrArg (fun z : Slot => z.2.1) he
  have ea := congrArg (fun z : Slot => z.2.2.1) he
  have eb := congrArg (fun z : Slot => z.2.2.2) he
  rw [← ei,← ej] at h'
  rw [← ej] at eq
  obtain ⟨e₁,e₂⟩ := divide_unique hp hi hj (hi.trans_le min_le_max) (hj.trans_le min_le_max) h h' eq
  obtain ⟨rfl,rfl⟩ := unsort ei e₁ ea
  obtain ⟨rfl,rfl⟩ := unsort ej e₂ eb
  rfl

theorem cardinal {p : ℕ} (hp : p.Prime) :
    ((states p).card : ℝ) ≤ 4*p*(1+(harmonic p.sqrt : ℝ)^2) := by
  let I := Icc 1 p.sqrt
  have hh : (∑ i ∈ I, (i : ℝ)⁻¹) = harmonic p.sqrt := by
    simp [I,harmonic_eq_sum_Icc]
  have hc : (states p).card ≤ (slots p).card := card_le_card_of_injOn encode (fun _ hz => encode_mem hz) (injection hp)
  apply (Nat.cast_le.mpr hc).trans
  have he (i j : ℕ) (hi : i ∈ I) (hj : j ∈ I) :
      ((p/(i*j) : ℕ) : ℝ) ≤ p*((i : ℝ)⁻¹*(j : ℝ)⁻¹) := by
    have hi' : 0 < i := (mem_Icc.mp hi).1
    have hj' : 0 < j := (mem_Icc.mp hj).1
    have h₁ : ((p/(i*j) : ℕ) : ℝ)*((i : ℝ)*j) ≤ p := by exact_mod_cast Nat.div_mul_le_self p (i*j)
    rw [mul_comm ((i : ℝ)⁻¹),← mul_inv_rev,← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h₁
  have hs : ((p.sqrt : ℝ)^2) ≤ p := by exact_mod_cast Nat.sqrt_le' p
  change ((slots p).card : ℝ) ≤ _
  simp only [slots,card_sigma,card_product,card_range,Fintype.card_prod,
    card_univ,Fintype.card_bool,Nat.reduceMul]
  push_cast
  rw [sum_product]
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, (p*(i : ℝ)⁻¹*(j : ℝ)⁻¹+1)*4 := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      nlinarith only [he i j hi hj]
    _ = 4*((p : ℝ)*(harmonic p.sqrt : ℝ)^2+(p.sqrt : ℝ)^2) := by
      have hI : I.card=p.sqrt := by simp [I]
      simp only [add_mul,add_comm _ (1 : ℝ),sum_add_distrib,← sum_mul,← mul_sum,one_mul,sum_const,nsmul_eq_mul,hI,hh]
      ring
    _ ≤ _ := by nlinarith only [hs]

#print axioms injection
#print axioms cardinal
end Arxiv.«2501.03234».ThetaPrimeSubtractiveCount
