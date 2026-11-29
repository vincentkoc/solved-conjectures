import Erdos478FiniteAnchorQuotients
import Erdos478ValuationLogBudget

/-! # The total prime-factor cost of all cross-window quotient collisions -/
namespace Erdos478.AnchorQuotients
open Finset Real
open scoped Classical
noncomputable section

def score (ℓ v p Q H : ℕ) : ℝ :=
  ∑ z∈pairs ℓ v Q H, ((Label.det z.1 z.2).natAbs.factorization p:ℝ)

def cost (Q H : ℕ) : ℝ := (1+2*((Q:ℝ)^2*(H:ℝ)^2))^2*(2*H*log (2*(Q:ℝ)*H))

theorem Label.fits_mono {ℓ v Q R H K : ℕ} {a : Label ℓ v} (ha : a.Fits Q H)
    (q : Q≤R) (h : H≤K) : a.Fits R K := by
  cases a with
  | one => trivial
  | forward w | backward w =>
    obtain ⟨qa,xa,ga⟩ := ha
    exact ⟨qa.trans q,xa.trans (Nat.mul_le_mul q h),ga.trans h⟩

theorem pairs_mono {ℓ v Q R H K : ℕ} (q : Q≤R) (h : H≤K) : pairs ℓ v Q H⊆pairs ℓ v R K := by
  rintro ⟨a,b⟩ m
  obtain ⟨fa,fb,ne⟩ := mem_pairs.mp m
  exact mem_pairs.mpr ⟨Label.fits_mono fa q h,Label.fits_mono fb q h,ne⟩

theorem score_budget (S : Finset ℕ) {ℓ v Q H : ℕ}
    (q : 0<Q) (h : 0<H) : ∑ p∈S,score ℓ v p Q H*log p≤cost Q H := by
  have per (z : Label ℓ v × Label ℓ v) (m : z∈pairs ℓ v Q H) :
      ∑ p∈S, ((Label.det z.1 z.2).natAbs.factorization p:ℝ)*log p≤2*(H:ℝ)*log (2*(Q:ℝ)*H) := by
    obtain ⟨fa,fb,ne⟩ := mem_pairs.mp m
    have pos := Int.natAbs_pos.mpr ne
    have height := Label.det_bound q h fa fb
    apply (PrimeSpacing.valuation_log_le S _).trans
    calc log ((Label.det z.1 z.2).natAbs:ℝ)≤log (((scale Q H)^2:ℕ):ℝ) :=
           log_le_log (Nat.cast_pos.mpr pos) (by exact_mod_cast height)
         _=2*(H:ℝ)*log (2*(Q:ℝ)*H) := by push_cast [scale];rw [log_pow,log_pow];ring
  simp only [score,sum_mul]
  rw [sum_comm]
  apply (sum_le_sum per).trans
  rw [sum_const,nsmul_eq_mul]
  have sz : ((pairs ℓ v Q H).card:ℝ)≤(1+2*((Q:ℝ)^2*(H:ℝ)^2))^2 := by exact_mod_cast pairs_card ℓ v Q H
  have lognonneg : 0≤log (2*(Q:ℝ)*H) := by
    apply log_nonneg
    have qr : (1:ℝ)≤Q := by exact_mod_cast q
    have hr : (1:ℝ)≤H := by exact_mod_cast h
    nlinarith [mul_le_mul qr hr zero_le_one (Nat.cast_nonneg (α:=ℝ) Q)]
  exact mul_le_mul_of_nonneg_right sz (by positivity)

def Hit (ℓ v p Q H : ℕ) : Prop := ∃ z∈pairs ℓ v Q H,p∣(Label.det z.1 z.2).natAbs

theorem hit_charge {ℓ v p Q H R K : ℕ} (prime : p.Prime)
    (q : Q≤R) (h : H≤K) (hit : Hit ℓ v p Q H) : 1≤score ℓ v p R K := by
  obtain ⟨z,m,dvd⟩ := hit
  have ne := (mem_pairs.mp m).2.2
  have pos := Int.natAbs_pos.mpr ne
  have charge : 1≤(Label.det z.1 z.2).natAbs.factorization p :=
    (prime.pow_dvd_iff_le_factorization pos.ne').mp (by simpa using dvd)
  unfold score
  exact (Nat.one_le_cast.mpr charge).trans (single_le_sum (fun z _ => Nat.cast_nonneg (α:=ℝ) ((Label.det z.1 z.2).natAbs.factorization p))
    (pairs_mono q h m))

#print axioms score_budget
#print axioms hit_charge
end
end Erdos478.AnchorQuotients
