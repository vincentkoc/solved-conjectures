import HosoyaHyperbolaCorrelations

/-! Sum short blocks inside one dyadic strip of a bilinear hyperbola. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Finset

private theorem from_square {x d t s U K : ℝ} (x0 : 0≤x) (d0 : 0≤d) (t0 : 0≤t)
    (u0 : 0≤U) (s0 : 0≤s) (k0 : 0≤K) (size : t≤s^2) (room : s^2*K≤d)
    (sq : x^2≤(d*U^2)*(t*(d+t*K))) : x≤2*d*U*s := by
  have inner : d+t*K≤2*d := by linarith [mul_le_mul_of_nonneg_right size k0]
  have bounds := mul_le_mul size inner (by positivity : 0≤d+t*K) (sq_nonneg s)
  have paid := sq.trans (mul_le_mul_of_nonneg_left bounds (by positivity))
  apply (sq_le_sq₀ x0 (by positivity : 0≤2*d*U*s)).mp
  nlinarith only [paid,sq_nonneg (d*U*s)]

theorem strip_bound {k M : ℕ} (hk : 0<k) (hM : 0<M) (b : ℤ)
    {a Y s : ℕ} (X : ℕ) (sp : 0<s) (size : s^2≤Y)
    (room : M*(3*k+M)*s^4≤a) (A c : ℕ→ℂ) {U : ℝ} (u0 : 0≤U)
    (weights : ∀ m∈Ico a (2*a), ‖A m‖≤U) (coeff : ∀ n∈range Y, ‖c n‖≤1) :
    ‖∑ m∈Ico a (2*a),A m*∑ n∈range Y,column X c (phase (angle k b M)) m n‖ * s ≤
      4*a*U*Y := by
  let z := phase (angle k b M)
  let H := s^2
  let F (j : ℕ) := (range Y).filter (fun n => n/H=j)
  let J := range (Y/H+1)
  let S := Ico a (2*a)
  have maps (n) (hn : n∈range Y) : n/H∈J := mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hn).le))
  have box (j : ℕ) : F j ⊆ Ico (j*H) (j*H+H) := by
    intro n h
    obtain ⟨_,eq⟩ := mem_filter.mp h
    rw [←eq]
    exact mem_Ico.mpr ⟨Nat.div_mul_le_self n H,Nat.lt_div_mul_add (by dsimp [H];positivity)⟩
  have tile (j : ℕ) : ‖∑ m∈S,A m*∑ n∈F j,column X c z m n‖≤2*a*U*s := by
    have raw := short_block hk hM b X a (2*a) (j*H) H (F j) (box j) A c weights
      (fun n hn => coeff n (mem_filter.mp hn).1)
    rw [show 2*a-a=a by omega] at raw
    have ct := card_le_card (box j)
    rw [Nat.card_Ico,Nat.add_sub_cancel_left] at ct
    apply from_square (K:=(M:ℝ)*(3*k+M)*H) (t:=((F j).card:ℝ)) (norm_nonneg _) (by positivity)
      (by positivity) u0 (by positivity) (by positivity) _ _ raw
    · exact_mod_cast ct
    · dsimp [H]
      push_cast
      have r : (M:ℝ)*(3*k+M)*s^4≤a := by exact_mod_cast room
      nlinarith only [r]
  have split (m) : (∑ n∈range Y,column X c z m n)=∑ j∈J,∑ n∈F j,column X c z m n :=
    (sum_fiberwise_of_maps_to maps _).symm
  change ‖∑ m∈S,A m*∑ n∈range Y,column X c z m n‖ * s≤_
  simp_rw [split,mul_sum]
  rw [sum_comm]
  have cap := (norm_sum_le ..).trans (sum_le_sum fun j (_ : j∈J) => tile j)
  simp only [sum_const,nsmul_eq_mul,J,card_range] at cap
  simp_rw [mul_sum] at cap
  have fit : (Y/H+1)*H≤2*Y := by
    rw [Nat.add_mul,one_mul];have := Nat.div_mul_le_self Y H;change H≤Y at size;omega
  have fc : ((Y/H+1:ℕ):ℝ)*s^2≤2*Y := by exact_mod_cast fit
  have paid := mul_le_mul_of_nonneg_left fc (by positivity : 0≤2*(a:ℝ)*U)
  nlinarith only [mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg s),paid]

#print axioms strip_bound
end Arxiv.«2211.10788».PrimeRotation
