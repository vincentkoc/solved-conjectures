import NearSquareCutoffControl
import NearSquareDistinctLargeFactors

/-! Positive proportions with distinct prime factors beyond a moving cutoff. -/
namespace PrimesAndPerfectSquares.PrimitiveFactors
open Finset Real Filter Asymptotics
open scoped Topology

private theorem coefficient {c : ℝ} (hc : 0 ≤ c) (hc' : c<1/2) :
    ∃ δ : ℝ, 0<δ ∧ (c+2*δ)*(2+3*δ)+2*(1/2+δ)*(1+δ)+δ < 2 := by
  let δ := (1-2*c)/40
  have pos : 0<δ := by dsimp [δ]; linarith
  have small : δ≤1/40 := by dsimp [δ]; linarith
  refine ⟨δ,pos,?_⟩
  have cc := mul_le_mul_of_nonneg_right hc'.le pos.le
  have dd := mul_le_mul_of_nonneg_right small pos.le
  have rel : 40*δ=1-2*c := by dsimp [δ]; ring
  nlinarith only [cc,dd,rel,pos]

theorem moving_count (pnt : SplitPNT) {K : ℕ → ℕ} (small : SmallCutoff K)
    (lower : ∀ᶠ N in atTop, N ≤ K N) {c : ℝ} (hc : 0 ≤ c) (hc' : c<1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ A : ℕ, A+N ≤ K N →
      c*N < ((largeInputs A N (K N)).card:ℝ) := by
  obtain ⟨δ,dp,gap⟩ := coefficient hc hc'
  let a := 1/2+δ
  have ap : (0:ℝ) < a := by dsimp [a]; linarith
  obtain ⟨C,split⟩ := split_weight_bound pnt (show 1/2<a by dsimp [a];linarith)
  have logN := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [cutoff_control small lower dp,eventually_ge_atTop (2:ℕ),
      logN.eventually_ge_atTop ((2+2*log 2+2*C)/δ)] with N ctl n₂ const
  intro A hA
  have np : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have nl : 0<log (N:ℝ) := log_pos (by exact_mod_cast (show 1<N by omega))
  let B := log (nearValue (A+N))
  have bn : 0 ≤ B := value_nonneg _
  have finite := finite_large_count A N (K N) (by omega)
  have prime := ctl.1
  have kw := ctl.2.1
  have ub := ctl.2.2 A hA
  have hconst := (div_le_iff₀ dp).mp const
  change 2+2*log 2+2*C ≤ log (N:ℝ)*δ at hconst
  by_contra! smallCount
  have pos : 0 ≤ (c+2*δ)*(N:ℝ) := mul_nonneg (by linarith) np.le
  have totalCount : ((largeInputs A N (K N)).card:ℝ)+2*(K N).primeCounting ≤ (c+2*δ)*N := by linarith
  have big := mul_le_mul_of_nonneg_right totalCount bn
  have cap := mul_le_mul_of_nonneg_left ub pos
  have weighted := (split (K N)).trans (add_le_add (mul_le_mul_of_nonneg_left kw ap.le) (le_refl C))
  have s := mul_le_mul_of_nonneg_left weighted (show (0:ℝ) ≤ 2*N by positivity)
  have e := mul_le_mul_of_nonneg_right hconst np.le
  have strict := mul_lt_mul_of_pos_right gap (mul_pos np nl)
  dsimp [a] at s
  change _ ≤ _*B at finite
  change B ≤ _ at ub
  change _ ≤ _*B at big
  change _*B ≤ _ at cap
  nlinarith only [finite,big,cap,s,e,strict]

theorem primitive_window (pnt : SplitPNT) {K : ℕ → ℕ} (small : SmallCutoff K)
    (lower : ∀ᶠ N in atTop, N ≤ K N) {c : ℝ} (hc : 0 ≤ c) (hc' : c<1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ A : ℕ, 2*(A+N) ≤ K N →
      ∃ S : Finset ℕ, S ⊆ range N ∧ c*N < (S.card:ℝ) ∧
        ∃ q : ℕ → ℕ, Set.InjOn q S ∧ ∀ i ∈ S, K N < q i ∧ IsPrimitiveAt (A+i) (q i) ∧
          (nearValue (A+i)).factorization (q i) = 1 := by
  classical
  filter_upwards [moving_count pnt small lower hc hc',eventually_ge_atTop (2:ℕ)] with N hN n₂
  intro A hA
  let S := largeInputs A N (K N)
  have data (i : ℕ) (hi : i ∈ S) :
      ∃ p : ℕ, K N<p ∧ p.Prime ∧ p ∣ (A+i)^2+1 ∧ 2≤A+i ∧ A+i≤A+N := by
    obtain ⟨mem,large⟩ := mem_filter.mp hi
    obtain ⟨p,ap,gt⟩ := large
    obtain ⟨prime,d,_⟩ := Nat.mem_primeFactors.mp ap
    have lt := mem_range.mp mem
    have nlarge : 2 ≤ A+i := by
      by_contra! smalln
      have decr := Nat.le_of_dvd (show 0 < nearValue (A+i) by simp [nearValue]) d
      interval_cases t : A+i <;> simp [nearValue] at decr <;> omega
    exact ⟨p,gt,prime,d,nlarge,by omega⟩
  choose q info using fun i : S => data i i.property
  let f := fun i : ℕ => if hi : i ∈ S then q ⟨i,hi⟩ else 0
  have facts (i : ℕ) (hi : i ∈ S) :
      K N < f i ∧ (f i).Prime ∧ f i ∣ (A+i)^2+1 ∧ 2≤A+i ∧ A+i≤A+N := by
    simpa only [f,dif_pos hi] using info ⟨i,hi⟩
  refine ⟨S,filter_subset _ _,hN A (by omega),f,?_,?_⟩
  · intro i hi j hj eq
    obtain ⟨lt,hp,di,si,ei⟩ := facts i hi
    obtain ⟨_,_,dj,sj,ej⟩ := facts j hj
    rw [←eq] at dj
    exact Nat.add_left_cancel (large_distinguishes hp (by omega : 2*(A+N)<f i) si sj ei ej di dj)
  · intro i hi
    obtain ⟨lt,hp,d,si,ei⟩ := facts i hi
    exact ⟨lt,(primitive_iff si).mpr ⟨hp,d,by omega⟩,large_multiplicity hp d (by omega) (by omega)⟩

#print axioms PrimesAndPerfectSquares.PrimitiveFactors.moving_count
#print axioms PrimesAndPerfectSquares.PrimitiveFactors.primitive_window

end PrimesAndPerfectSquares.PrimitiveFactors
