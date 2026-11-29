import Green33CoverCountingFinite
import Green33UniformDefectCount
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-!
# The sharp leading logarithmic rate for a linear defect
-/

/-! Binomial denominators in the quadratic order range. -/
namespace Green33AbsoluteCounting

/-- Binomial denominators at the pair-count scale, with constants independent
of the group and the allowed number of errors. -/
theorem quadratic_denominator (N k : ℕ) (kp : 0<k)
    (top : N≤k^2) (room : k^2≤4*(N+1-k)) :
    ((k:ℝ)/4)^k ≤ (N.choose k:ℝ) ∧ (N.choose k:ℝ) ≤ (Real.exp 1*k)^k := by
  have p : (0:ℝ)<k := by exact_mod_cast kp
  have fp : (0:ℝ)<k.factorial := by exact_mod_cast k.factorial_pos
  have f : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  have rs : (k:ℝ)^2≤4*((N+1-k:ℕ):ℝ) := by exact_mod_cast room
  have cap : (N:ℝ)≤(k:ℝ)^2 := by exact_mod_cast top
  have large := Real.pow_div_factorial_le_exp (k:ℝ) p.le k
  rw [←show Real.exp 1 ^ k = Real.exp k by rw [←Real.exp_nat_mul,mul_one]] at large
  constructor
  · apply le_trans _ (Nat.pow_le_choose k N)
    apply (le_div_iff₀ fp).mpr
    calc
      _ ≤ ((k:ℝ)/4)^k*(k:ℝ)^k := mul_le_mul_of_nonneg_left f (by positivity)
      _ = ((k:ℝ)^2/4)^k := by rw [←mul_pow];congr 1;ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) k
  · apply (Nat.choose_le_pow_div k N).trans
    apply (div_le_iff₀ fp).mpr
    calc
      _ ≤ ((k:ℝ)^2)^k := pow_le_pow_left₀ (Nat.cast_nonneg _) cap k
      _ = (k:ℝ)^k*(k:ℝ)^k := by rw [sq,mul_pow]
      _ ≤ (k:ℝ)^k*((Real.exp 1)^k*k.factorial) := mul_le_mul_of_nonneg_left ((div_le_iff₀ fp).mp large) (by positivity)
      _ = _ := by rw [mul_pow];ring

#print axioms quadratic_denominator
end Green33AbsoluteCounting

/-! The probability of any nonempty family in the linear defect window. -/
open Finset Filter Green33CoverCounting Green33TranslateOverlap
open scoped Pointwise Topology
namespace Green33AbsoluteCounting
universe v

noncomputable def frequencyConstant (C : ℕ) : ℝ :=
  4*(1296*(67*(4*(C:ℝ)+1))*(Real.exp 1)^5)

private theorem pair_room (N k C : ℕ) (large : 4*C+4≤k) (kn : k≤N)
    (pairs : (k+1).choose 2≤N+C*k) : k^2≤4*(N+1-k) := by
  have p : (((k+1).choose 2:ℕ):ℝ)≤(N:ℝ)+(C:ℝ)*k := by exact_mod_cast pairs
  rw [Nat.cast_choose_two,Nat.cast_add_one] at p
  have r : 4*(C:ℝ)+4≤k := by exact_mod_cast large
  have h : (k:ℝ)^2≤4*((N+1-k:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_add_one]
    nlinarith [mul_le_mul_of_nonneg_right r (Nat.cast_nonneg k (α:=ℝ))]
  exact_mod_cast h

/-- A nonempty event made up of qualifying k-sets has probability between
two explicit powers of order 1/k. The lower bound uses just one witness. -/
theorem subfamily_frequency (C : ℕ) : ∀ᶠ k : ℕ in atTop,
    ∀ (G : Type v) [AddCommGroup G] [Fintype G] [DecidableEq G] (H : Finset (Finset G)),
      H.Nonempty → H⊆linearDefectSeeds G k C →
      let p := (H.card:ℝ)/((Fintype.card G).choose k:ℝ)
      (1/(Real.exp 1*k))^k≤p ∧ p≤(frequencyConstant C/k)^k := by
  filter_upwards [linear_defect_count.{v} C,eventually_ge_atTop (4*C+4)] with k count large
  intro G _ _ _ H non sub
  let N := Fintype.card G
  let T := 1296*(67*(4*(C:ℝ)+1))*(Real.exp 1)^5
  have tp : 0≤T := by dsimp [T];positivity
  obtain ⟨A,ha⟩ := non
  have mem := mem_filter.mp (sub ha)
  have sz := (mem_powersetCard.mp mem.1).2
  have kn : k≤N := sz ▸ card_le_univ A
  have kp : 0<k := by omega
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  have cap : N≤k^2 := linear_holes_order_cap A C k sz mem.2.1 (by omega)
  have pair : (k+1).choose 2≤N+C*k := by
    have b := mem.2.2
    change (A.card+1).choose 2-(A+A).card≤C*k at b
    rw [sz] at b
    have inc : (A+A).card≤N := card_le_univ _
    omega
  obtain ⟨lo,hi⟩ := quadratic_denominator N k kp cap (pair_room N k C large kn pair)
  have den : (0:ℝ)<N.choose k := by exact_mod_cast Nat.choose_pos kn
  have one : (1:ℝ)≤H.card := by exact_mod_cast card_pos.mpr ⟨A,ha⟩
  have bound : (H.card:ℝ)≤T^k := (show (H.card:ℝ)≤(linearDefectSeeds G k C).card by exact_mod_cast card_le_card sub).trans (count G)
  change _ ≤ (H.card:ℝ)/(N.choose k:ℝ) ∧ _ ≤ _
  constructor
  · rw [div_pow,one_pow]
    exact div_le_div₀ (by positivity) one den hi
  · calc
      _ ≤ T^k/((k:ℝ)/4)^k := div_le_div₀ (by positivity) bound (by positivity) lo
      _ = _ := by rw [←div_pow];congr 1;dsimp [frequencyConstant,T];field_simp

/-- At orders within Ck below the number of unordered pairs, an existing
exact ordinary basis has the same uniform-event probability bounds. -/
theorem exact_frequency (C : ℕ) : ∀ᶠ k : ℕ in atTop,
    ∀ (G : Type v) [AddCommGroup G] [Fintype G] [DecidableEq G],
      (k+1).choose 2≤Fintype.card G+C*k → (eligible G k 0).Nonempty →
      (1/(Real.exp 1*k))^k≤fraction G k 0 ∧ fraction G k 0≤(frequencyConstant C/k)^k := by
  filter_upwards [subfamily_frequency.{v} C] with k freq
  intro G _ _ _ ord existsBasis
  apply freq G (eligible G k 0) existsBasis
  intro A ha
  have mem := mem_filter.mp ha
  have size := (mem_powersetCard.mp mem.1).2
  have noHoles : (A+A)ᶜ.card=0 := by have := mem.2; omega
  have full := card_compl_add_card (A+A)
  refine mem_filter.mpr ⟨mem.1,by rw [noHoles];exact Nat.zero_le _,?_⟩
  rw [sumExcess,size]
  omega

#print axioms subfamily_frequency
#print axioms exact_frequency
end Green33AbsoluteCounting

/-! The leading logarithmic probability when the power bounds match up to constants. -/
open Filter
open scoped Topology
namespace Green33AbsoluteCounting

theorem log_frequency_squeeze {ι : Type*} {l : Filter ι} (k : ι→ℕ) (p : ι→ℝ)
    (grow : Tendsto k l atTop) {L U : ℝ} (lp : 0<L) (up : 0<U)
    (bounds : ∀ᶠ i in l, (L/(k i:ℝ))^(k i)≤p i ∧ p i≤(U/(k i:ℝ))^(k i)) :
    Tendsto (fun i => Real.log (p i)/((k i:ℝ)*Real.log (k i))) l (𝓝 (-1)) := by
  have logs := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow)
  have lim (c : ℝ) : Tendsto (fun i => Real.log c/Real.log (k i)-1) l (𝓝 (-1)) := by
    simpa using ((tendsto_const_nhds (x:=Real.log c)).div_atTop logs).sub_const 1
  have sides : ∀ᶠ i in l, Real.log L/Real.log (k i)-1 ≤ Real.log (p i)/((k i:ℝ)*Real.log (k i)) ∧
      Real.log (p i)/((k i:ℝ)*Real.log (k i)) ≤ Real.log U/Real.log (k i)-1 := by
    filter_upwards [bounds,grow.eventually (eventually_gt_atTop 1)] with i hi h
    let n : ℝ := k i
    have np : 1<n := by dsimp [n];exact_mod_cast h
    have nz : 0<n := by linarith
    have pos : 0<Real.log n := Real.log_pos np
    have id (c : ℝ) (cp : 0<c) : Real.log ((c/n)^(k i))/(n*Real.log n) = Real.log c/Real.log n-1 := by
      rw [Real.log_pow,Real.log_div cp.ne' nz.ne']
      change n*(Real.log c-Real.log n)/(n*Real.log n)=_
      field_simp
    have low := Real.log_le_log (pow_pos (div_pos lp nz) _) hi.1
    have high := Real.log_le_log ((pow_pos (div_pos lp nz) _).trans_le hi.1) hi.2
    rw [←id L lp,←id U up]
    exact ⟨div_le_div_of_nonneg_right low (mul_pos nz pos).le,
      div_le_div_of_nonneg_right high (mul_pos nz pos).le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim L) (lim U) (sides.mono fun _ h => h.1) (sides.mono fun _ h => h.2)

#print axioms log_frequency_squeeze
end Green33AbsoluteCounting

/-! Sharp leading logarithmic probability, conditional on a nonempty event. -/
open Finset Filter Green33CoverCounting
open scoped Pointwise Topology
namespace Green33AbsoluteCounting

theorem subfamily_log_limit {ι : Type*} {l : Filter ι}
    (G : ι→Type*) [∀ i,AddCommGroup (G i)] [∀ i,Fintype (G i)] [∀ i,DecidableEq (G i)]
    (k : ι→ℕ) (C : ℕ) (H : (i : ι)→Finset (Finset (G i))) (grow : Tendsto k l atTop)
    (non : ∀ᶠ i in l,(H i).Nonempty) (sub : ∀ᶠ i in l,H i⊆linearDefectSeeds (G i) (k i) C) :
    Tendsto (fun i => Real.log ((H i).card/((Fintype.card (G i)).choose (k i):ℝ))/
      ((k i:ℝ)*Real.log (k i))) l (𝓝 (-1)) := by
  apply log_frequency_squeeze k _ grow (L:=1/Real.exp 1) (U:=frequencyConstant C)
    (by positivity) (by unfold frequencyConstant;positivity)
  filter_upwards [grow.eventually (subfamily_frequency C),non,sub] with i hi hn hs
  simpa only [div_div] using hi (G i) (H i) hn hs

/-- In the exact-cover event the linear budget amounts to the single
size condition on the modulus. -/
theorem exact_log_limit {ι : Type*} {l : Filter ι}
    (G : ι→Type*) [∀ i,AddCommGroup (G i)] [∀ i,Fintype (G i)] [∀ i,DecidableEq (G i)]
    (k : ι→ℕ) (C : ℕ) (grow : Tendsto k l atTop)
    (ord : ∀ᶠ i in l,(k i+1).choose 2≤Fintype.card (G i)+C*k i)
    (non : ∀ᶠ i in l,(eligible (G i) (k i) 0).Nonempty) :
    Tendsto (fun i => Real.log (fraction (G i) (k i) 0)/((k i:ℝ)*Real.log (k i))) l (𝓝 (-1)) := by
  apply log_frequency_squeeze k _ grow (L:=1/Real.exp 1) (U:=frequencyConstant C)
    (by positivity) (by unfold frequencyConstant;positivity)
  filter_upwards [grow.eventually (exact_frequency C),ord,non] with i hi ho hn
  simpa only [div_div] using hi (G i) ho hn

#print axioms subfamily_log_limit
#print axioms exact_log_limit
end Green33AbsoluteCounting
