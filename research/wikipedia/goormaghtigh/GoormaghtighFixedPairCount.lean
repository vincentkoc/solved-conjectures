import GoormaghtighOddWitnesses

/-! # The counting consequence of fixed-length finiteness -/

namespace Goormaghtigh.FixedLengths
open Finset Filter

/-- The fixed-exponent finiteness theorem of Davenport, Lewis and Schinzel, in bounded form. -/
def FixedPairBound : Prop :=
  ∀ d e : ℕ, 3 ≤ d → 3 ≤ e → d≠e → ∃ B : ℕ, ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → x≠y →
    repunit x d=repunit y e → repunit x d ≤ B

open Classical in
noncomputable def allValues (X : ℕ) := (Icc 1 X).filter IsGoormaghtighNumber

private theorem bounded_box (h : FixedPairBound) (m : ℕ) : ∃ B : ℕ,
    ∀ x y d e : ℕ, 2 ≤ x → 2 ≤ y → x≠y → 3 ≤ d → 3 ≤ e → d ≤ m → e ≤ m →
      repunit x d=repunit y e → repunit x d ≤ B := by
  classical
  let bound (p : ℕ × ℕ) : ℕ := if hp : 3 ≤ p.1 ∧ 3 ≤ p.2 ∧ p.1≠p.2 then
    (h p.1 p.2 hp.1 hp.2.1 hp.2.2).choose else 0
  let I := (range (m+1)).product (range (m+1))
  refine ⟨I.sup bound,?_⟩
  intro x y d e hx hy xy hd he dm em eq
  have diff : d≠e := by
    rintro rfl
    have mono {a b : ℕ} (ab : a < b) : repunit a d < repunit b d :=
      sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left ab.le i)
        ⟨1,mem_range.mpr (by omega),by simpa⟩
    rcases Nat.lt_or_gt_of_ne xy with u|u
    · exact (mono u).ne eq
    · exact (mono u).ne' eq
  have hb : repunit x d ≤ bound (d,e) := by
    dsimp [bound]
    rw [dif_pos ⟨hd,he,diff⟩]
    exact (h d e hd he diff).choose_spec x y hx hy xy eq
  exact hb.trans (Finset.le_sup (f:=bound) (show (d,e) ∈ I from
    mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩))

/-- Above the fixed box, one representation has a large length and a small base. -/
private theorem long_row {x d N T m : ℕ} (hx : 2 ≤ x) (hd : m < d) (hm : 0 < m)
    (he : repunit x d=N) (cap : N ≤ T^m) (expCap : T^m≤2^T) : x ≤ T ∧ d ≤ T+1 := by
  have top : x^(d-1) ≤ N := by
    rw [←he]
    exact single_le_sum (f:=fun i ↦ x^i) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (by omega))
  have xb : x^m ≤ T^m := (Nat.pow_le_pow_right (by omega) (by omega : m ≤ d-1)).trans (top.trans cap)
  have db : (2:ℕ)^(d-1)≤2^T := (Nat.pow_le_pow_left hx _).trans ((top.trans cap).trans expCap)
  exact ⟨(Nat.pow_le_pow_iff_left hm.ne').mp xb,by
    have := (pow_le_pow_iff_right₀ (by decide : 1<(2:ℕ))).mp db
    omega⟩

/-- A fixed-length bound gives a quadratic count on each fixed power scale. -/
theorem power_count (h : FixedPairBound) (m : ℕ) (hm : 0 < m) :
    ∀ᶠ T : ℕ in atTop, (allValues (T^m)).card≤3*T^2 := by
  classical
  obtain ⟨B,hB⟩ := bounded_box h m
  have expCap : ∀ᶠ T : ℕ in atTop, T^m≤2^T := by
    filter_upwards [(isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) m (by norm_num : 1<(2:ℝ))).bound (by norm_num : (0:ℝ)<1)] with T ht
    simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(T:ℝ)^m),
      abs_of_nonneg (by positivity : 0≤(2:ℝ)^T),one_mul] at ht
    exact_mod_cast ht
  filter_upwards [expCap,eventually_ge_atTop B,eventually_ge_atTop 1] with T grow limit tp
  let rows := ((Icc 1 T).product (Icc 1 (T+1))).image fun p ↦ repunit p.1 p.2
  have cover : allValues (T^m) ⊆ Icc 1 B ∪ rows := by
    intro N hn
    obtain ⟨hi,x,y,d,e,hx,hy,xy,hd,he,ex,ey⟩ := mem_filter.mp hn
    have cap := (mem_Icc.mp hi).2
    have place {a l : ℕ} (ha : 2 ≤ a) (hl : m < l) (eq : repunit a l=N) : N ∈ rows := by
      have b := long_row ha hl hm eq cap grow
      exact mem_image.mpr ⟨(a,l),mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,b.1⟩,mem_Icc.mpr ⟨by omega,b.2⟩⟩,eq⟩
    by_cases dm : d ≤ m
    · by_cases em : e ≤ m
      · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,ex ▸ hB x y d e hx hy xy hd he dm em (ex.trans ey.symm)⟩)
      · exact mem_union_right _ (place hy (by omega) ey)
    · exact mem_union_right _ (place hx (by omega) ex)
  have rowSize : rows.card ≤ T*(T+1) := card_image_le.trans (by simp)
  have fin : (allValues (T^m)).card ≤ B+rows.card := by
    simpa using (card_le_card cover).trans (card_union_le _ _)
  nlinarith only [fin,rowSize,limit,Nat.mul_le_mul_left T tp]

end Goormaghtigh.FixedLengths

#print axioms Goormaghtigh.FixedLengths.power_count
