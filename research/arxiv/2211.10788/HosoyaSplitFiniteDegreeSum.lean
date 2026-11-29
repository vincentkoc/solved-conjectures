import HosoyaSplitPrimePowerBox
import HosoyaSplitPrimeSplittingTests
import HosoyaSplitTestFieldDegrees

/-! Finite mixed-degree Chebotarev sums and their split-prime meaning. -/

namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Finset Polynomial Filter Topology Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

variable (S : Finset Nat.Primes) {k : ℕ}

def conductor (f : S → State k) := encoded S (fun l => longExp (f l))
def shortOrder (f : S → State k) := encoded S (fun l => shortExp (f l))
def extraOrder (f : S → State k) := encoded S (fun l => longExp (f l)-shortExp (f l))
def coeff (f : S → State k) := ∏ l, sign (f l)

theorem orders (f : S → State k) : shortOrder S f*extraOrder S f=conductor S f := long_short S f

abbrev fullAt (n i p : ℕ) := ∀ t : Fin 4, primeRoots (tests ℤ n i t) p=(tests ℤ n i t).natDegree

def sieveValue (k p : ℕ) : ℝ := ∑ f : S → State k, coeff S f * if fullAt (conductor S f) (shortOrder S f) p then 1 else 0
def fieldSum (k : ℕ) : ℝ := ∑ f : S → State k, coeff S f * (Module.finrank ℚ (TestField (conductor S f) (shortOrder S f)):ℝ)⁻¹

theorem field_sum_mean (A : PrimeAverage) (k : ℕ) :
    Tendsto (fun X => A.avg X (sieveValue S k)) atTop (𝓝 (fieldSum S k)) := by
  let T := fun (f : S → State k) (p : ℕ) => if fullAt (conductor S f) (shortOrder S f) p then (1:ℝ) else 0
  have each (f : S → State k) : Tendsto (fun X => A.avg X (T f)) atTop
      (𝓝 (Module.finrank ℚ (TestField (conductor S f) (shortOrder S f)):ℝ)⁻¹) := by
    apply (full_family_mean A (tests ℤ (conductor S f) (shortOrder S f))
      (tests_good (encoded_pos S _) (encoded_pos S _))).congr
    intro X
    apply congrArg (A.avg X)
    funext p
    by_cases h : fullAt (conductor S f) (shortOrder S f) p
    · rw [if_pos h]; exact (if_pos h).symm
    · rw [if_neg h]; exact (if_neg h).symm
  have lim := tendsto_finsetSum (univ : Finset (S → State k)) (fun f _ => (each f).const_mul (coeff S f))
  have eq : sieveValue S k=∑ f : S → State k, coeff S f • T f := by ext p; simp [sieveValue,T,Finset.sum_apply]
  simp only [eq,map_sum,map_smul,smul_eq_mul]
  exact lim

def threshold (k : ℕ) := max 11 (univ.sup (fun f : S → State k => cutoff (conductor S f) (shortOrder S f)))

theorem inside_threshold (f : S → State k) : cutoff (conductor S f) (shortOrder S f)≤threshold S k :=
  (le_sup (f:=fun f : S → State k => cutoff (conductor S f) (shortOrder S f)) (mem_univ f)).trans (le_max_right _ _)

theorem split_box {p : ℕ} [Fact p.Prime] (L : Logs p) (large : threshold S k<p) :
    sieveValue S k p = if ∀ l : S, passes (prime S l) k ((p-1).gcd L.a) ((p-1).gcd L.b) then 1 else 0 := by
  let U := (p-1).gcd L.a
  let V := (p-1).gcd L.b
  let w (l : S) (s : State k) := if prime S l^longExp s∣U ∧ prime S l^shortExp s∣V then sign s else 0
  have row (f : S → State k) : fullAt (conductor S f) (shortOrder S f) p ↔
      ∀ l : S, prime S l^longExp (f l)∣U ∧ prime S l^shortExp (f l)∣V := by
    have h := tests_in_split_group (i:=shortOrder S f) (j:=extraOrder S f) (encoded_pos S _) (encoded_pos S _) L
    rw [orders S f] at h
    rw [fullAt,h ((inside_threshold S f).trans_lt large)]
    exact (and_congr (encoded_dvd_iff S _ _) (encoded_dvd_iff S _ _)).trans forall_and.symm
  have eq (f : S → State k) : coeff S f*(if fullAt (conductor S f) (shortOrder S f) p then 1 else 0)=∏ l,w l (f l) := by
    dsimp only [w]
    rw [prod_ite_zero]
    simp only [mem_univ,forall_const]
    by_cases h : fullAt (conductor S f) (shortOrder S f) p
    · rw [if_pos h,if_pos ((row f).mp h),mul_one]; rfl
    · rw [if_neg h,if_neg (mt (row f).mpr h),mul_zero]
  simp only [sieveValue,eq,←Fintype.prod_sum]
  change (∏ l : S, ∑ s : State k, if prime S l^longExp s∣U ∧ prime S l^shortExp s∣V then sign s else 0)=_
  simp_rw [pointwise_inversion]
  rw [prod_ite_zero]
  simp [U,V]

theorem nonsplit_box {p : ℕ} [Fact p.Prime] (ns : ¬IsSquare (5:ZMod p)) (large : threshold S k<p) :
    sieveValue S k p=0 := by
  apply sum_eq_zero
  intro f _
  have no : ¬fullAt (conductor S f) (shortOrder S f) p := by
    intro seen
    have sp := (test_prime_roots_iff (encoded_pos S _) (encoded_pos S _) ((inside_threshold S f).trans_lt large)).mp seen 1
    change (X^2-C (5:ZMod p)).Splits at sp
    obtain ⟨s,hs⟩ := sp.exists_eval_eq_zero (by rw [degree_X_pow_sub_C (by decide : 0<2)]; decide)
    apply ns
    exact (isSquare_iff_exists_sq _).mpr ⟨s,(show s^2=5 by simpa [sub_eq_zero] using hs).symm⟩
  simp [no]

#print axioms field_sum_mean
#print axioms split_box
#print axioms nonsplit_box
end
end Arxiv.«2211.10788».HosoyaSplitDensity
