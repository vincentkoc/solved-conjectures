import RationalDistanceEdgeWindow
import RationalDistanceEdgeRunge

/-! An effective denominator cutoff when the limiting slope is Pythagorean. -/

set_option pp.fullNames true

namespace RationalDistanceProblem.Edge

private theorem leg_size {k x y : ℤ} (hk : 0<k) (hx : 0≤x) (he : k*(2*x+k)=y^2) :
    2*x+1≤y^2 ∧ k*x≤y^2 := by
  rw [← he]
  constructor
  · nlinarith [mul_nonneg (show 0≤k-1 by omega) (show 0≤2*x+k by omega)]
  · exact mul_le_mul_of_nonneg_left (by omega) hk.le

theorem leg_bounds {q x y a b : ℤ} (h : Bottom q x y a b) :
    q≤y^2 ∧ max (a-x) (b-(q-x)) * min x (q-x) ≤ y^2 := by
  obtain ⟨hk,hl,h₀,h₁⟩ := gaps h
  obtain ⟨h₀',h₀''⟩ := leg_size hk h.left h₀
  obtain ⟨h₁',h₁''⟩ := leg_size hl (by linarith [h.right]) h₁
  refine ⟨by omega,?_⟩
  rcases le_total (a-x) (b-(q-x)) with hab | hba
  · rw [max_eq_right hab]
    exact (mul_le_mul_of_nonneg_left (min_le_right ..) hl.le).trans h₁''
  · rw [max_eq_left hba]
    exact (mul_le_mul_of_nonneg_left (min_le_left ..) hk.le).trans h₀''

/-- An effective finite maximum indexed only by the bound on the two gaps. -/
def contactCutoff (K : ℤ) : ℕ :=
  (Finset.Icc 1 K).sup fun k => (Finset.Icc 1 K).sup fun l =>
    (Finset.Icc 1 (3*K)).sup fun s =>
      (rungeBound s (coeff₃ k l) (coeff₂ k l) (coeff₁ k l) (coeff₀ k l)).toNat^2

theorem square_cutoff {q x y a b z K : ℤ} (h : Bottom q x y a b)
    (hz : z^2=x^2+(q-y)^2) (hkK : a-x≤K) (hlK : b-(q-x)≤K)
    (hsquare : IsSquare (coeff₄ (a-x) (b-(q-x)))) : q.toNat ≤ contactCutoff K := by
  let k := a-x
  let l := b-(q-x)
  obtain ⟨hk,hl,_,_⟩ := gaps h
  change 0<k at hk
  change 0<l at hl
  change k≤K at hkK
  change l≤K at hlK
  obtain ⟨u,hu⟩ := hsquare
  let s := |u|
  have hs : coeff₄ k l=s^2 := by rw [sq_abs]; exact hu.trans (pow_two _).symm
  have hspos : 0<s := by
    have hp : 0<coeff₄ k l := by unfold coeff₄; positivity
    have hn : 0 ≤ s := abs_nonneg _
    nlinarith
  have hsK : s≤3*K := by
    have hh₁ : l^2 ≤ K^2 := by gcongr
    have hh₂ : (k+l)^2 ≤ (2*K)^2 := by gcongr; omega
    unfold coeff₄ at hs
    by_contra! hn
    nlinarith [mul_pos (show 0<s-3*K by omega) (show 0<s+3*K by omega)]
  have hd := discriminant_ne_zero hk hl
  have he := (third_corner h hz).symm.trans (quartic_expansion k l y)
  rw [hs] at hd he
  have hy := square_leading_bound hspos hd he
  have hq : q.toNat ≤ (rungeBound s (coeff₃ k l) (coeff₂ k l) (coeff₁ k l) (coeff₀ k l)).toNat^2 := by
    calc q.toNat ≤ (y^2).toNat := Int.toNat_le_toNat (leg_bounds h).1
         _ = y.toNat^2 := by simp [Int.toNat_pow_of_nonneg h.above.le]
         _ ≤ _ := Nat.pow_le_pow_left (Int.toNat_le_toNat hy) _
  apply hq.trans
  have mk : k∈Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega,hkK⟩
  have ml : l∈Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega,hlK⟩
  have ms : s∈Finset.Icc 1 (3*K) := Finset.mem_Icc.mpr ⟨by omega,hsK⟩
  exact (Finset.le_sup (f:=fun s => (rungeBound s (coeff₃ k l) (coeff₂ k l) (coeff₁ k l)
    (coeff₀ k l)).toNat^2) ms).trans ((Finset.le_sup (f:=fun l =>
    (Finset.Icc 1 (3*K)).sup fun s => (rungeBound s (coeff₃ k l) (coeff₂ k l) (coeff₁ k l)
    (coeff₀ k l)).toNat^2) ml).trans (Finset.le_sup (f:=fun k => (Finset.Icc 1 K).sup fun l =>
    (Finset.Icc 1 (3*K)).sup fun s => (rungeBound s (coeff₃ k l) (coeff₂ k l) (coeff₁ k l)
    (coeff₀ k l)).toNat^2) mk))

end RationalDistanceProblem.Edge

#print axioms RationalDistanceProblem.Edge.leg_bounds
#print axioms RationalDistanceProblem.Edge.square_cutoff
