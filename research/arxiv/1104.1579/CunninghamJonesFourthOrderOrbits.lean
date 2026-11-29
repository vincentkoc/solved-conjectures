import Mathlib.Tactic

/-! Primitive solutions of the signed Pell equations for a fourth-order factor split. -/
namespace CunninghamChain.JonesShiftedFour

def orbit (k s : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,s)
  | n+1 => let p := orbit k s n; (p.2,k*p.2+p.1)

def conic (k u v : ℕ) : Prop :=
  (v:ℤ)^2-(k:ℤ)*u*v-(u:ℤ)^2=k ∨ (v:ℤ)^2-(k:ℤ)*u*v-(u:ℤ)^2= -(k:ℤ)

def product (k s n : ℕ) := (orbit k s n).1 * (orbit k s n).2

private theorem descent {k u v : ℕ} (hu : 1<u) (hv : u<v)
    (cop : u.Coprime v) (h : conic k u v) :
    ∃ w : ℕ, 0<w ∧ w<u ∧ v=k*u+w ∧ w.Coprime u ∧ conic k w u := by
  have u2 : (2:ℤ) ≤ u := by exact_mod_cast hu
  have vt : (u:ℤ)<v := by exact_mod_cast hv
  have k0 : (0:ℤ) ≤ k := by positivity
  have kv : (k:ℤ)<v := by
    by_contra! ge
    have gap : (v:ℤ) < u*v-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr u2) (show (0:ℤ) ≤ v by positivity)]
    have big := mul_le_mul_of_nonneg_right ge (show (0:ℤ) ≤ u*v-1 by omega)
    rcases h with h|h <;> nlinarith [mul_lt_mul_of_pos_left gap (show (0:ℤ)<v by omega)]
  have ku : k*u ≤ v := by
    by_contra! gt
    have gz : (v:ℤ)+1 ≤ (k:ℤ)*u := by exact_mod_cast gt
    have big := mul_le_mul_of_nonneg_right gz (show (0:ℤ) ≤ v by positivity)
    rcases h with h|h <;> nlinarith
  obtain ⟨w,eq⟩ := Nat.exists_eq_add_of_le ku
  have gcd : w.Coprime u := by simpa [eq,Nat.coprime_comm, Nat.mul_comm] using cop
  have wp : 0<w := by
    by_contra! wz
    have : w=0 := by omega
    simp_all
  have wz : (v:ℤ)=k*u+w := by exact_mod_cast eq
  have wu : w ≤ u := by
    by_contra! gt
    have gz : (u:ℤ)+1 ≤ w := by exact_mod_cast gt
    have big := mul_le_mul_of_nonneg_right gz (show (0:ℤ) ≤ v by positivity)
    have sq : (u:ℤ)^2<(u:ℤ)*v := by nlinarith [mul_lt_mul_of_pos_left vt (show (0:ℤ)<u by omega)]
    rcases h with h|h <;> nlinarith [congrArg (fun x : ℤ => x*(v:ℤ)) wz]
  have lt : w<u := by
    by_contra! ge
    obtain rfl := le_antisymm ge wu
    simp_all
  refine ⟨w,wp,lt,eq,gcd,?_⟩
  rcases h with h|h
  · right
    rw [wz] at h
    linear_combination -h
  · left
    rw [wz] at h
    linear_combination -h

/-- Every strictly ordered primitive positive solution starts at (1,k+1) or (1,k−1). -/
theorem orbit_of_conic {k u v : ℕ} (hu : 0<u) (hv : u<v)
    (cop : u.Coprime v) (h : conic k u v) :
    ∃ s n, (s=k+1 ∨ s+1=k) ∧ 1<s ∧ orbit k s n=(u,v) := by
  induction u using Nat.strong_induction_on generalizing v with
  | h u ih =>
    by_cases one : u=1
    · subst u
      have vz : (1:ℤ)<v := by exact_mod_cast hv
      refine ⟨v,0,?_,hv,rfl⟩
      rcases h with h|h
      · left
        have : ((v:ℤ)+1)*((v:ℤ)-k-1)=0 := by push_cast at h; nlinarith only [h]
        rcases mul_eq_zero.mp this with l|r <;> omega
      · right
        have : ((v:ℤ)-1)*((v:ℤ)-k+1)=0 := by push_cast at h; nlinarith only [h]
        rcases mul_eq_zero.mp this with l|r <;> omega
    · obtain ⟨w,wp,lt,eq,cw,hw⟩ := descent (by omega) hv cop h
      obtain ⟨s,n,hs,sp,orb⟩ := ih w lt wp lt cw hw
      exact ⟨s,n+1,hs,sp,by simp [orbit,orb,eq]⟩

#print axioms orbit_of_conic
private theorem ordered (k s n : ℕ) (hk : 0<k) (hs : 1 ≤ s) :
    (orbit k s n).1 ≤ (orbit k s n).2 := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    simp only [orbit]
    have := Nat.mul_le_mul_right (orbit k s n).2 (show 1 ≤ k from hk)
    simpa only [one_mul] using this.trans (Nat.le_add_right _ _)

private theorem double_product {k s : ℕ} (hk : 0<k) (hs : 1 ≤ s) (n : ℕ) :
    2*product k s n ≤ product k s (n+1) := by
  have h := ordered k s n hk hs
  have mul : (orbit k s n).2 ≤ k*(orbit k s n).2 := by
    simpa only [one_mul] using Nat.mul_le_mul_right (orbit k s n).2 (show 1 ≤ k from hk)
  unfold product
  simp only [orbit]
  nlinarith only [Nat.mul_le_mul_left (orbit k s n).2 (show
    2*(orbit k s n).1 ≤ k*(orbit k s n).2+(orbit k s n).1 by omega)]

/-- Both coordinates at depth two have polynomial growth in the quotient k.
Every additional step at least doubles their product. -/
theorem orbit_size {k s : ℕ} (hk : 0<k) (hs : 1<s) (edge : s=k+1 ∨ s+1=k) (r : ℕ) :
    (2^(r/5)*max 1 (k-1))^5 ≤ product k s (r+2) := by
  let b := max 1 (k-1)
  have bk : b ≤ k := by dsimp [b]; omega
  have bs : b ≤ s := by rcases edge with h|h <;> dsimp [b] <;> omega
  have sq : b^2 ≤ k*s+1 := (show b^2 ≤ k*s by simpa [sq] using Nat.mul_le_mul bk bs).trans (by omega)
  have cube : b^3 ≤ k*(k*s+1)+s := by
    have := Nat.mul_le_mul bk sq
    nlinarith only [this,Nat.zero_le s]
  have base : b^5 ≤ product k s 2 := by
    change _ ≤ (k*s+1)*(k*(k*s+1)+s)
    simpa [←pow_add] using Nat.mul_le_mul sq cube
  have growth : 2^r * b^5 ≤ product k s (r+2) := by
    induction r with
    | zero => simpa using base
    | succ r ih =>
      have h := double_product hk (show 1 ≤ s by omega) (r+2)
      rw [pow_succ]
      nlinarith only [ih,h]
  have exponent : (r/5)*5 ≤ r := by omega
  rw [mul_pow,←pow_mul]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) exponent)).trans growth

#print axioms orbit_size
end CunninghamChain.JonesShiftedFour
