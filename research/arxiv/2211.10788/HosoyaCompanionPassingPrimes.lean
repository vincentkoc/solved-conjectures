import HosoyaCompanionOrbitSeparation

/-! A product bound for the primes accepting a spurious companion pair. -/
namespace Arxiv.«2211.10788».CompanionPrimeTests
open Finset Real
open scoped Classical

def probes (Q : ℕ) : Finset ℕ := (2*Q).primesLE.filter (fun p => Q<p ∧ p%220=111)

noncomputable def passing (Q a b : ℕ) : Finset ℕ := (probes Q).filter (fun p => hit p a b)

theorem defect_bound {a b : ℕ} (inc : a≤b) : defect a b≤(b+4)^4 := by
  have le : (a:ℤ)≤b := by exact_mod_cast inc
  have an : (0:ℤ)≤a := by positivity
  have bn : (0:ℤ)≤b := by positivity
  have cap : (norm a b).natAbs≤b^2 := by
    zify
    unfold norm
    apply abs_le.mpr
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr le) bn,mul_nonneg (sub_nonneg.mpr le) (add_nonneg bn an)]
    · nlinarith only [mul_nonneg an bn,sq_nonneg (a:ℤ)]
  have bd := Int.natAbs_sub_le ((norm a b)^2) 121
  rw [Int.natAbs_pow] at bd
  change defect a b≤(norm a b).natAbs^2+121 at bd
  exact bd.trans ((Nat.add_le_add_right (Nat.pow_le_pow_left cap 2) 121).trans (by nlinarith))

theorem probe_mem {p Q : ℕ} : p∈probes Q ↔ Q<p ∧ p≤2*Q ∧ p.Prime ∧ p%220=111 := by
  simp only [probes,mem_filter,Nat.mem_primesLE]
  tauto

theorem spurious_product {Q a b : ℕ} (large : 22≤Q) (inc : a<b) (falsePair : ¬genuine a b) :
    Q^(passing Q a b).card ≤ (b+4)^4 := by
  let S := passing Q a b
  have member {p : ℕ} (hp : p∈S) : p∈probes Q ∧ hit p a b := mem_filter.mp hp
  by_cases empty : S=∅
  · change Q^S.card≤_
    rw [empty,card_empty,pow_zero]
    exact Nat.one_le_pow _ _ (by omega)
  have pos : 0<defect a b := by
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨low,_,pr,tag⟩ := probe_mem.mp (member hp).1
    exact Nat.pos_of_ne_zero (fun z => falsePair (detect_zero_defect pr (large.trans_lt low) tag inc z (member hp).2))
  have div := S.prod_primes_dvd (defect a b) (fun p hp => (probe_mem.mp (member hp).1).2.2.1.prime)
    (fun p hp => hit_divides (member hp).2)
  have prod : Q^S.card ≤ ∏ p∈S,p := by
    simpa using prod_le_prod' (s:=S) (f:=fun _ => Q) (g:=id) (fun p hp => (probe_mem.mp (member hp).1).1.le)
  exact prod.trans ((Nat.le_of_dvd pos div).trans (defect_bound inc.le))

theorem spurious_log_bound {Q a b : ℕ} (large : 22≤Q) (inc : a<b) (falsePair : ¬genuine a b) :
    ((passing Q a b).card:ℝ)*log Q ≤ 4*log (b+4:ℕ) := by
  have h := spurious_product large inc falsePair
  have eq : ((Q:ℝ)^(passing Q a b).card)≤((b+4:ℕ):ℝ)^4 := by exact_mod_cast h
  have pos : 0<(Q:ℝ) := by exact_mod_cast (show 0<Q by omega)
  simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (pow_pos pos _) eq

#print axioms defect_bound
#print axioms spurious_product
#print axioms spurious_log_bound
end Arxiv.«2211.10788».CompanionPrimeTests
