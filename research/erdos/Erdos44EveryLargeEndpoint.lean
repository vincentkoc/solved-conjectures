import Erdos44FixedPrefixGain
import Green39ThetaSpacingInput

/-! Prime windows transfer the finite saving in length to every large
endpoint. The coefficient gain depends only on the size of the fixed prefix. -/

open Filter Finset Erdos44CyclicSeedPacking Erdos44FixedPrefixGain
  Green39PrimeLogApproximation Green39ThetaSpacingInput

namespace Erdos44EveryLargeEndpoint

noncomputable def gain (m : ℕ) : ℝ := 1/(64*(scale m:ℝ))

theorem gain_bounds (m : ℕ) : 0 < gain m ∧ gain m ≤ 1/64 := by
  have k : 1 ≤ scale m := by dsimp [scale];omega
  have kr : (1:ℝ) ≤ scale m := by exact_mod_cast k
  unfold gain
  constructor
  · positivity
  · apply one_div_le_one_div_of_le (by norm_num)
    linarith

theorem endpoint {m : ℕ} {M p L x : ℝ} (xs : 2*x^2=L)
    (pp : 0 ≤ p) (up : p ≤ (1+4*gain m)*x)
    (block : 2*(scale m:ℝ)*M+(p-1)*p ≤ 4*(scale m:ℝ)*((p-1)*p)) : M ≤ L := by
  let K : ℝ := scale m
  let h := gain m
  have hk : 1 ≤ K := by change (1:ℝ) ≤ (scale m:ℝ); exact_mod_cast (show 1 ≤ scale m by dsimp [scale];omega)
  obtain ⟨hp,small⟩ := gain_bounds m
  change 0 < h at hp
  change h ≤ 1/64 at small
  change 2*K*M+(p-1)*p ≤ 4*K*((p-1)*p) at block
  have id : 64*K*h=1 := by dsimp [h,gain,K,scale];field_simp
  have cap : M ≤ 2*(1-16*h)*p^2 := by
    apply le_of_mul_le_mul_left (a:=2*K) _ (by linarith)
    have link : 2*K*(2*(1-16*h)*p^2)=(4*K-1)*p^2 := by
      linear_combination -p^2*id
    rw [link]
    nlinarith only [block,mul_nonneg (show 0 ≤ 4*K-1 by linarith) pp]
  have poly : (1-16*h)*(1+4*h)^2 ≤ 1 := by nlinarith only [hp.le,sq_nonneg h,pow_nonneg hp.le 3]
  calc
    M ≤ 2*(1-16*h)*p^2 := cap
    _ ≤ 2*(1-16*h)*((1+4*h)*x)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pp up 2) (by linarith)
    _ = 2*((1-16*h)*(1+4*h)^2)*x^2 := by ring
    _ ≤ 2*1*x^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
    _ = L := by linarith

theorem size_lower {m : ℕ} {p b x : ℝ} (xp : 0 ≤ x) (big : 4 ≤ gain m*x)
    (lo : (1+3*gain m)*x ≤ p)
    (count : 64*(scale m:ℝ)*(p-1) ≤ 64*(scale m:ℝ)*b+(p-1)) :
    (1+gain m)*x ≤ b := by
  let K : ℝ := scale m
  let h := gain m
  obtain ⟨hp,small⟩ := gain_bounds m
  change 0 < h at hp
  change h ≤ 1/64 at small
  have id : h*(64*K)=1 := by dsimp [h,gain,K,scale];field_simp
  change 64*K*(p-1) ≤ 64*K*b+(p-1) at count
  have retain : (1-h)*(p-1) ≤ b := by
    have cmp := mul_le_mul_of_nonneg_left count hp.le
    calc
      (1-h)*(p-1) = h*(64*K)*(p-1)-h*(p-1) := by rw [id];ring
      _ ≤ h*(64*K)*b := by linarith only [show h*(64*K)*(p-1) ≤ h*(64*K)*b+h*(p-1) by linarith only [cmp]]
      _ = b := by rw [id,one_mul]
  change 4 ≤ h*x at big
  have margin : 6*h^2*x ≤ h*x := by
    have fac : 6*h ≤ 1 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right fac (mul_nonneg hp.le xp)]
  calc
    (1+h)*x ≤ (1-h)*((1+3*h)*x-1) := by nlinarith only [big,margin,hp.le]
    _ ≤ (1-h)*(p-1) := mul_le_mul_of_nonneg_left (by linarith only [lo]) (by linarith)
    _ ≤ b := retain

theorem every_endpoint (pnt : MangoldtLimit) {N : ℕ} (A : Finset ℕ)
    (old : ∀ a∈A,a ≤ N) (sa : IsSidon (A:Set ℕ)) :
    ∀ᶠ L : ℕ in atTop, N<L ∧ ∃ B⊆Icc (N+1) L, IsSidon (↑(A∪B):Set ℕ) ∧
      ((1+gain A.card)/Real.sqrt 2)*Real.sqrt L ≤ (A∪B).card := by
  let h := gain A.card
  let X := fun L : ℕ => Real.sqrt ((L:ℝ)/2)
  let y := fun L : ℕ => (1+3*h)*X L
  obtain ⟨hp,small⟩ := gain_bounds A.card
  change 0 < h at hp
  have xd : Tendsto X atTop atTop := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ)<2))
  have yd : Tendsto y atTop atTop := xd.const_mul_atTop (by positivity)
  let r := (1+4*h)/(1+3*h)
  have hr : 1 < r := by dsimp [r];rw [lt_div_iff₀ (by positivity)];linarith
  let T := scale A.card*(N+2)+128*scale A.card*A.card^2+2
  filter_upwards [yd.eventually (dense (theta_limit pnt) hr),
    yd.eventually_ge_atTop (T+1:ℕ), (xd.const_mul_atTop hp).eventually_ge_atTop 4,
    eventually_gt_atTop N] with L ⟨p,pp,lo,hi⟩ large big nl
  have pbig : T+1 ≤ p := by exact_mod_cast large.trans lo.le
  obtain ⟨M,B,_,sub,sid,cap,counts⟩ := prime_block A sa old pp (show T ≤ p-1 by omega)
  have p1 : (1:ℕ) ≤ p := pp.one_le
  have capR : 2*(scale A.card:ℝ)*(M:ℝ)+((p:ℝ)-1)*p ≤ 4*(scale A.card:ℝ)*(((p:ℝ)-1)*p) := by
    exact_mod_cast (by exact cap : 2*scale A.card*M+(p-1)*p ≤ 4*scale A.card*((p-1)*p))
  have cntR : 64*(scale A.card:ℝ)*((p:ℝ)-1) ≤ 64*(scale A.card:ℝ)*(B.card:ℝ)+((p:ℝ)-1) := by
    exact_mod_cast (by exact counts : 64*scale A.card*(p-1) ≤ 64*scale A.card*B.card+(p-1))
  have x0 : 0 ≤ X L := Real.sqrt_nonneg _
  have sqx : 2*(X L)^2=(L:ℝ) := by dsimp [X];rw [Real.sq_sqrt (by positivity)];ring
  have up : (p:ℝ) ≤ (1+4*h)*X L := hi.trans_eq (by dsimp [r,y];field_simp)
  have ml : M ≤ L := by exact_mod_cast endpoint sqx (Nat.cast_nonneg p) up capR
  have lower := size_lower x0 big lo.le cntR
  refine ⟨nl,B,fun z hz => ?_,sid,?_⟩
  · obtain ⟨zlo,zhi⟩ := mem_Icc.mp (sub hz)
    exact mem_Icc.mpr ⟨zlo,zhi.trans ml⟩
  · have rt : X L=Real.sqrt L/Real.sqrt 2 := Real.sqrt_div (by positivity) _
    have inc : (B.card:ℝ) ≤ (A∪B).card := by exact_mod_cast card_le_card (subset_union_right (s₁:=A) (s₂:=B))
    calc
      _ = (1+gain A.card)*X L := by rw [rt];ring
      _ ≤ _ := lower.trans inc

end Erdos44EveryLargeEndpoint
