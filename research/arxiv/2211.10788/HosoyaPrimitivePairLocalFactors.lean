import HosoyaFullSourceMotion
import HosoyaSymmetricCharacterMass

/-! The affine local factor for two torus elements to avoid the same prime conductor. -/
namespace Arxiv.«2211.10788».SimultaneousPrimitive
open Finset OddHosoyaAction HosoyaCoindexFibres AlmostPrimeSupport Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

def loss (q : ℕ) : ℝ := (2*q-1)/((q:ℝ)^2*(q-1))
def keep (q : ℕ) (x : Bool → ℕ) : ℝ := if x false≠q ∧ x true≠q then 1 else 0

theorem full_target {n : ℕ} [NeZero n] (M : Motion n) :
    M.fixedCount true=n ↔ M.slope=1 ∧ M.target=0 := full_source (exchange n M)

theorem local_mean {q : ℕ} [Fact q.Prime] :
    uniform (Motion q) (fun M => keep q M.fixedCount)=1-loss q := by
  let src := fun M : Motion q => statistic q false M.fixedCount
  let tgt := fun M : Motion q => src (exchange q M)
  let both := fun M : Motion q => statistic q true M.fixedCount
  have id : (fun M : Motion q => keep q M.fixedCount)=(fun _ => 1)-src-tgt+both := by
    funext M
    change _=1-statistic q false M.fixedCount-statistic q false (exchange q M).fixedCount+
      statistic q true M.fixedCount
    rw [statistic_eq,statistic_eq,statistic_eq]
    simp only [keep,ne_eq,full_source,full_target]
    change _=1-(if M.slope=1 ∧ M.source=0 ∧ _ then 1 else 0)-
      (if M.slope=1 ∧ M.target=0 ∧ _ then 1 else 0)+(if M.slope=1 ∧ M.source=0 ∧ _ then 1 else 0)
    by_cases a : M.slope=1 <;> by_cases b : M.source=0 <;> by_cases c : M.target=0 <;> simp [a,b,c,exchange]
  have perm : uniform _ tgt=uniform _ src := by
    change (∑ M,src (exchange q M))/_=(∑ M,src M)/_
    rw [Equiv.sum_comp]
  have s : uniform _ src=1/((q:ℝ)*q.totient) := affine_probability q false
  have b : uniform _ both=1/((q:ℝ)^2*q.totient) := affine_probability q true
  rw [id,map_add,map_sub,map_sub,uniform_one,perm,s,b,Nat.totient_prime (Fact.out : q.Prime),
    Nat.cast_sub (Fact.out : q.Prime).one_le,Nat.cast_one]
  have big : (1:ℝ)<q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  unfold loss
  field_simp <;> ring

theorem local_twist {q : ℕ} [Fact q.Prime] (odd : Odd q) {h : q∣q} :
    uniform (Motion q) (fun M => slopeChar h M*keep q M.fixedCount)= -loss q := by
  have id : (fun M : Motion q => slopeChar h M*keep q M.fixedCount)=
      slopeChar h+(fun M => keep q M.fixedCount)-(fun _ => 1) := by
    funext M
    change _=slopeChar h M+keep q M.fixedCount-1
    by_cases eq : M.slope=1
    · have one : slopeChar h M=1 := by simp [slopeChar,Layer.cycloChar,eq,unitAt]
      rw [one];ring
    · have k : keep q M.fixedCount=1 := by simp [keep,full_source,full_target,eq]
      rw [k];ring
  rw [id,map_sub,map_add,slope_char_zero odd h,local_mean,uniform_one]
  ring

#print axioms local_mean
#print axioms local_twist
end
end Arxiv.«2211.10788».SimultaneousPrimitive
