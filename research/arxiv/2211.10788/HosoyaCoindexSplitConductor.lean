import HosoyaSplitDicksonPowers
import HosoyaCoindexForcedSplitting
import HosoyaSplitFixedSourceDensity

/-! Complete splitting tests for the full source fibre, with an optional target root. -/
namespace Arxiv.«2211.10788».HosoyaCoindexFibres
open Polynomial DicksonDivisors HosoyaSplitDensity HosoyaGlobalRank Erdos478.RootMoments
open scoped Classical
noncomputable section

def splitEvent (n : ℕ) (joint : Bool) (p : ℕ) : Prop :=
  IsSquare (5:ZMod p) ∧ coindexEvent n joint p

theorem split_joint_full {p n : ℕ} [hp : Fact p.Prime] (hn : 0<n) (bound : cutoff n n<p) :
    splitEvent n true p ↔ fullAt n n p := by
  have big : 11<p := (le_max_right n 11).trans_lt ((le_max_left _ _).trans_lt bound)
  have eq (L : Logs p) : fullAt n n p ↔ n∣coindex p ∧ n∣(p-1).gcd L.b := by
    simpa only [mul_one,fullAt,L.coindex_eq big] using
      tests_in_split_group hn (by decide : 0<1) L (by simpa only [mul_one] using bound)
  have implies (h : fullAt n n p) : IsSquare (5:ZMod p) := by
    have sp := (test_prime_roots_iff hn hn bound).mp h 1
    change (X^2-C (5:ZMod p)).Splits at sp
    obtain ⟨s,hs⟩ := sp.exists_eval_eq_zero (by rw [degree_X_pow_sub_C (by decide : 0<2)];decide)
    exact (isSquare_iff_exists_sq _).mpr ⟨s,(show s^2=5 by simpa [sub_eq_zero] using hs).symm⟩
  constructor
  · rintro ⟨sp,_,rank,target⟩
    obtain ⟨L⟩ := exists_logs big sp
    have dv := (coindex_factor_iff big n).mpr rank
    have nd := (L.coindex_eq big ▸ dv).trans (Nat.gcd_dvd_left ..)
    exact (eq L).mpr ⟨dv,(split_target_gcd big hn nd L).mp (target rfl)⟩
  · intro full
    have sp := implies full
    obtain ⟨L⟩ := exists_logs big sp
    obtain ⟨dv,tar⟩ := (eq L).mp full
    have nd := (L.coindex_eq big ▸ dv).trans (Nat.gcd_dvd_left ..)
    exact ⟨sp,big,(coindex_factor_iff big n).mp dv,fun _ => (split_target_gcd big hn nd L).mpr tar⟩

theorem split_source_full {p n : ℕ} [hp : Fact p.Prime] (hn : 0<n) (bound : cutoff n 1<p) :
    splitEvent n false p ↔ fullAt n 1 p := by
  have big : 11<p := (le_max_right n 11).trans_lt ((le_max_left _ _).trans_lt bound)
  rw [←source_full hn bound]
  constructor
  · rintro ⟨sq,_,r,_⟩; exact ⟨hp,big,sq,(coindex_factor_iff big n).mpr r⟩
  · rintro ⟨_,_,sq,d⟩;exact ⟨sq,big,(coindex_factor_iff big n).mp d,by simp⟩

#print axioms split_joint_full
#print axioms split_source_full
end
end Arxiv.«2211.10788».HosoyaCoindexFibres
