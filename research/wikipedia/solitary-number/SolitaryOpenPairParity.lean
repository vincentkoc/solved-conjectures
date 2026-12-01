import SolitaryEulerClearing

/-! A partially included prime-power pair prevents equality by parity. -/
open Finset
namespace SolitaryNumber.ClubHeight

private theorem odds {s : Finset ℕ} {f : ℕ → ℕ} (h : ∀ i ∈ s, Odd (f i)) :
    Odd (∏ i ∈ s, f i) :=
  Finset.prod_induction f Odd (fun _ _ => Odd.mul) (by decide) h

private theorem clear_tail (s : Finset ℕ) (h : ∀ q ∈ s, 0 < q) :
    tailProduct s * (∏ q ∈ s, (q : ℚ)) = (∏ q ∈ s, ((q-1 : ℕ) : ℚ)) := by
  rw [tailProduct,← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro q hq
  have pos := h q hq
  rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
  field_simp

theorem unfinished_tail_ne {W Z : Finset ℕ} {q g : ℕ → ℕ}
    (sub : W ⊂ Z) (base : ∀ p ∈ Z, 1 < p) (odd : ∀ p ∈ Z, Odd p)
    (larger : ∀ p ∈ Z, p < q p) (oddq : ∀ p ∈ Z, Odd (q p)) (inj : Set.InjOn q Z)
    (geom : ∀ p ∈ Z, q p-1=(p-1)*g p) :
    tailProduct W ≠ tailProduct (Z.image q) := by
  intro eq
  let T := Z.image q
  have clearW := clear_tail W (fun p hp => (base p (sub.1 hp)).le)
  have clearT := clear_tail T (by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (Nat.zero_le p).trans_lt (larger p hp))
  have same : (∏ p ∈ W, (p-1))*(∏ v ∈ T, v) = (∏ v ∈ T, (v-1))*(∏ p ∈ W, p) := by
    have rat : (∏ p ∈ W, ((p-1 : ℕ) : ℚ))*(∏ v ∈ T, (v : ℚ)) =
        (∏ v ∈ T, ((v-1 : ℕ) : ℚ))*(∏ p ∈ W, (p : ℚ)) := by
      rw [← clearW,← clearT]
      linear_combination (∏ p ∈ W, (p : ℚ))*(∏ v ∈ T, (v : ℚ))*eq
    apply (Nat.cast_inj (R := ℚ)).mp
    simpa only [Nat.cast_mul,Nat.cast_prod] using rat
  have tg : (∏ v ∈ T, (v-1))=(∏ p ∈ Z, (p-1))*(∏ p ∈ Z, g p) := by
    rw [show T=Z.image q from rfl,prod_image inj,← prod_mul_distrib]
    exact prod_congr rfl geom
  have cd : 0 < ∏ p ∈ W, (p-1) := Finset.prod_pos (by intro p hp; have := base p (sub.1 hp); omega)
  rw [tg,← Finset.prod_sdiff (f := fun p : ℕ => p-1) sub.1] at same
  have cancel : (∏ v ∈ T,v) = (∏ p ∈ Z\W,(p-1))*(∏ p ∈ Z,g p)*(∏ p ∈ W,p) := by
    apply Nat.eq_of_mul_eq_mul_right cd
    linear_combination same
  obtain ⟨p,hp⟩ := sdiff_nonempty_of_card_lt_card (card_lt_card sub)
  have hop := odd p (mem_sdiff.mp hp).1
  have two : 2 ∣ p-1 := by obtain ⟨u,hu⟩ := hop; omega
  have he := two.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p-1) hp)
  have right : 2 ∣ (∏ p ∈ Z\W,(p-1))*(∏ p ∈ Z,g p)*(∏ p ∈ W,p) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left he _) _
  rw [← cancel] at right
  have hl : Odd (∏ v ∈ T,v) := by
    rw [show T=Z.image q from rfl,prod_image inj]
    exact odds oddq
  obtain ⟨u,hu⟩ := hl
  omega

/-- Equality at an initial segment itself is impossible with an unfinished pair when
the completed geometric sums and B are odd. This statement does not assume a full equality. -/
theorem unfinished_prefix_ne {A B : ℕ} {U V : Finset ℕ} {q g : ℕ → ℕ}
    (sub : V ⊂ U) (hb : Odd B) (odd : ∀ p ∈ U, Odd p) (base : ∀ p ∈ U, 1 < p)
    (larger : ∀ p ∈ V, p < q p) (inj : Set.InjOn q V)
    (geom : ∀ p ∈ V, q p-1=(p-1)*g p) (hg : ∀ p ∈ V, Odd (g p)) :
    (A : ℚ)*tailProduct U ≠ (B : ℚ)*tailProduct (V.image q) := by
  intro eq
  let T := V.image q
  have clearU := clear_tail U (fun p hp => (base p hp).le)
  have clearT := clear_tail T (by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (Nat.zero_le p).trans_lt (larger p hp))
  have same : A*(∏ p ∈ U, (p-1))*(∏ v ∈ T, v) =
      B*(∏ v ∈ T, (v-1))*(∏ p ∈ U, p) := by
    apply (Nat.cast_inj (R := ℚ)).mp
    simp only [Nat.cast_mul,Nat.cast_prod]
    rw [← clearU,← clearT]
    linear_combination (∏ p ∈ U, (p : ℚ))*(∏ v ∈ T, (v : ℚ))*eq
  have tg : (∏ v ∈ T, (v-1))=(∏ p ∈ V, (p-1))*(∏ p ∈ V, g p) := by
    rw [show T=V.image q from rfl,prod_image inj,← prod_mul_distrib]
    exact prod_congr rfl geom
  have cd : 0 < ∏ p ∈ V, (p-1) := Finset.prod_pos (by intro p hp; have := base p (sub.1 hp); omega)
  rw [tg,← Finset.prod_sdiff (f := fun p : ℕ => p-1) sub.1] at same
  have cancel : A*(∏ p ∈ U\V, (p-1))*(∏ v ∈ T, v) = B*(∏ p ∈ V,g p)*(∏ p ∈ U,p) := by
    apply Nat.eq_of_mul_eq_mul_right cd
    linear_combination same
  obtain ⟨p,hp⟩ := sdiff_nonempty_of_card_lt_card (card_lt_card sub)
  have hop := odd p (mem_sdiff.mp hp).1
  have two : 2 ∣ p-1 := by obtain ⟨u,hu⟩ := hop; omega
  have hl := two.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p-1) hp)
  have evenLeft : 2 ∣ A*(∏ p ∈ U\V, (p-1))*(∏ v ∈ T, v) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hl _) _
  rw [cancel] at evenLeft
  obtain ⟨u,hu⟩ := (hb.mul (odds hg)).mul (odds odd)
  omega

#print axioms SolitaryNumber.ClubHeight.unfinished_prefix_ne
#print axioms SolitaryNumber.ClubHeight.unfinished_tail_ne
end SolitaryNumber.ClubHeight
