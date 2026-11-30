import HosoyaProgressionPrimeProfiles
import HosoyaOddCoprimeMotions
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Polynomial index classes in the simultaneous affine root law. -/
namespace Arxiv.«2211.10788».PolynomialPrimeSupport
open Finset Polynomial OddHosoyaAction Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

def value {n : ℕ} (P : ℤ[X]) (x : ZMod n) := P.eval₂ (Int.castRingHom (ZMod n)) x

theorem map_value {m n : ℕ} (f : ZMod m →+* ZMod n) (P : ℤ[X]) (x : ZMod m) :
    f (value P x)=value P (f x) := by
  unfold value;rw [hom_eval₂];congr 1;exact Subsingleton.elim _ _

def allowed {n : ℕ} (P : ℤ[X]) (M : Motion n) : Prop :=
  ∃ x i : ZMod n, value P x*M.source-M.target+M.slope.val*i=i

def indicator (b : Prop) : ℝ := if b then 1 else 0

def residues (P : ℤ[X]) (q : ℕ) [NeZero q] := univ.image (value (n:=q) P)

theorem fixed_iff {n : ℕ} [NeZero n] (M : Motion n) (r : ℕ) : 0 < M.offsetFixed r ↔
    ∃ i : ZMod n, (r:ZMod n)*M.source-M.target+M.slope.val*i=i := by
  rw [Motion.offsetFixed,card_pos]
  constructor
  · rintro ⟨i,hi⟩;exact ⟨i,(mem_filter.mp hi).2⟩
  · rintro ⟨i,hi⟩;exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

theorem allowed_iff {n : ℕ} [NeZero n] (P : ℤ[X]) (M : Motion n) :
    allowed P M ↔ ∃ x : ZMod n, 0 < M.offsetFixed (value P x).val := by
  simp only [fixed_iff,ZMod.natCast_zmod_val,allowed]

theorem local_survival {q : ℕ} [Fact q.Prime] (P : ℤ[X]) :
    uniform (Motion q) (fun M => indicator (allowed P M))=
      1-((q:ℝ)+1-(residues P q).card)/(q:ℝ)^2 := by
  let S := residues P q
  have nonempty : S.Nonempty := ⟨value P 0,mem_image_of_mem _ (mem_univ _)⟩
  let w (M : Motion q) := offsetsEmpty S (fun j => M.offsetFixed j.val.val)
  have single (M : Motion q) : indicator (allowed P M)=1-w M := by
    have eq : (∀ j:S, M.offsetFixed j.val.val=0) ↔ ¬allowed P M := by
      rw [allowed_iff];simp only [not_exists,Nat.not_lt,nonpos_iff_eq_zero]
      constructor
      · intro h x;exact h ⟨_,mem_image_of_mem _ (mem_univ x)⟩
      · intro h j
        obtain ⟨x,_,hx⟩ := mem_image.mp j.property
        simpa [hx] using h x
    change indicator (allowed P M)=1-(if ∀ j:S, M.offsetFixed j.val.val=0 then 1 else 0)
    by_cases h : allowed P M
    · rw [if_neg (fun all => eq.mp all h)];simp [indicator,h]
    · rw [if_pos (eq.mpr h)];simp [indicator,h]
  have ex := offset_empty_law S nonempty
  change uniform (Motion q) w=_ at ex
  rw [←ex]
  change (∑ M : Motion q, indicator (allowed P M))/(Fintype.card (Motion q):ℝ)=
    1-(∑ M : Motion q,w M)/(Fintype.card (Motion q):ℝ)
  simp_rw [single]
  rw [sum_sub_distrib]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [sub_div,div_self (by positivity)]

#print axioms map_value
#print axioms allowed_iff
#print axioms local_survival
end
end Arxiv.«2211.10788».PolynomialPrimeSupport
