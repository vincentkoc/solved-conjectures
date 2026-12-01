import HosoyaInertGapRootTests
import HosoyaOddFirstLossMotions

/-! The first failed target lift fixes the common slope. The two source
tests and two target tests then read exact divisibility of translations. -/
namespace Arxiv.«2211.10788».NormOrderGaps
open OddHosoyaAction HosoyaCoindexFibres Finset
open scoped Classical
noncomputable section

def LayerValue (q r : ℕ) {n : ℕ} (x : ZMod n) := q^r∣x.val ∧ ¬q^(r+1)∣x.val

private theorem zero_iff {n d : ℕ} [NeZero n] (dv : d∣n) (x : ZMod n) :
    ZMod.castHom dv (ZMod d) x=0 ↔ d∣x.val := by
  rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]

private theorem unit_slope {q k : ℕ} [Fact q.Prime] (M : Motion (q^(k+1)))
    (low : 0<(M.reduce (Motion.stepDvd q k)).fixedCount true) (lost : M.fixedCount true=0) :
    M.slope=1 := by
  let A : Motion (q^(k+1)) := ⟨M.slope,0,M.target⟩
  have nonempty : 0<A.fixedCount false := by
    rw [Motion.fixedCount,card_pos,filter_nonempty_iff]
    exact ⟨0,mem_univ _,by simp [A,Motion.apply]⟩
  exact ((Motion.fresh_iff A).mp ⟨nonempty,lost,low⟩).1

private theorem slope_test {n d : ℕ} [NeZero n] [NeZero d] (dv : d∣n) (M : Motion n)
    (one : M.slope=1) (b : Bool) :
    (M.reduce dv).fixedCount b=d ↔ d∣(if b then M.target else M.source).val := by
  let B := M.reduce dv
  let A : Motion d := ⟨B.slope,if b then B.target else B.source,0⟩
  have eq : B.fixedCount b=A.fixedCount false := by cases b <;> rfl
  have bs : B.slope=1 := by simp [B,Motion.reduce,one]
  change B.fixedCount b=d ↔ _
  rw [eq,full_source]
  change (B.slope=1 ∧ (if b then B.target else B.source)=0) ↔ _
  simp only [bs,true_and,eq_self]
  cases b <;> exact zero_iff dv _

theorem motion_cell {q h k : ℕ} [Fact q.Prime] (hk : h≤k) (M : Motion (q^(k+1)))
    (v : ℕ → Bool → ℕ)
    (read : ∀ r (hr : r≤k+1) b, v r b=(M.reduce (pow_dvd_pow q hr)).fixedCount b) :
    Cell q h k v ↔ M.slope=1 ∧ LayerValue q h M.source ∧ LayerValue q k M.target := by
  have ident : M.reduce (dvd_refl (q^(k+1)))=M := by
    apply Motion.ext <;> simp [Motion.reduce]
  have high : v (k+1) true=M.fixedCount true := by rw [read _ le_rfl,ident]
  have pos : 0<q^k := pow_pos (Fact.out : q.Prime).pos _
  have full (r : ℕ) (le : r≤k+1) (one : M.slope=1) (b : Bool) :
      v r b=q^r ↔ q^r∣(if b then M.target else M.source).val := by
    rw [read _ le];exact slope_test _ M one b
  have z (one : M.slope=1) : v (k+1) true=0 ↔ ¬q^(k+1)∣M.target.val := by
    rw [high,show M.fixedCount true=0 ↔ ¬0<M.fixedCount true by omega,target_present M one]
    exact not_congr (by simpa only [ZMod.castHom_self,RingHom.id_apply] using zero_iff (dvd_refl (q^(k+1))) M.target)
  constructor
  · rintro ⟨a,b,c,d⟩
    have one : M.slope=1 := unit_slope M (by rw [←read _ (Nat.le_succ k) true,c];exact pos) (high ▸ d)
    exact ⟨one,⟨(full _ (by omega) one false).mp a,fun t => b ((full _ (by omega) one false).mpr t)⟩,
      (full _ (by omega) one true).mp c,(z one).mp d⟩
  · rintro ⟨one,⟨a,b⟩,c,d⟩
    exact ⟨(full _ (by omega) one false).mpr a,fun t => b ((full _ (by omega) one false).mp t),
      (full _ (by omega) one true).mpr c,(z one).mpr d⟩

#print axioms motion_cell
end
end Arxiv.«2211.10788».NormOrderGaps
