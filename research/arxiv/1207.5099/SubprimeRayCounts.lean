import SubprimeGcdBasin
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Totient

/-! Multipliers reaching their own gcd form exactly the reduced residue classes for one
squarefree period. Every full period contains precisely its totient many such multipliers. -/
namespace Arxiv.«1207.5099».DilationBasins
open Finset

def period (s : ℕ × ℕ) := primorial (threshold s-1)

theorem test_iff_coprime {g t : ℕ} (hg : 1<g) :
    t ≤ g.minFac ↔ (primorial (t-1)).Coprime g := by
  have pg := Nat.minFac_prime (by omega : g≠1)
  constructor
  · intro h
    by_contra bad
    obtain ⟨q,pq,hq,dq⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have a := pq.dvd_primorial_iff.mp hq
    have b := Nat.minFac_le_of_dvd pq.two_le dq
    have := pq.two_le
    omega
  · intro cop
    by_contra! bad
    have q := pg.dvd_primorial_iff.mpr (by omega : g.minFac ≤ t-1)
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨g.minFac,pg,q,Nat.minFac_dvd _⟩ cop

theorem reaches_at_time {g : ℕ} (hg : 1<g) {s : ℕ × ℕ}
    (ha : 0<s.1) (hb : 0<s.2) (hc : Nat.Coprime s.1 s.2) :
    (step^[2*max s.1 s.2]) (dilate g s)=(g,g) ↔ (period s).Coprime g := by
  constructor
  · intro h
    exact (test_iff_coprime hg).mp ((basin_iff hg ha hb hc).mp ⟨_,h⟩)
  · intro h
    have ok := (test_iff_coprime (t:=threshold s) hg).mpr h
    rw [iterate_of_test hg _ ha hb ok, terminate _ ha hb hc le_rfl]
    simp [dilate]

theorem original {g : ℕ} (hg : 1<g) {s : ℕ × ℕ}
    (ha : 0<s.1) (hb : 0<s.2) (hc : Nat.Coprime s.1 s.2) (ok : (period s).Coprime g) :
    EventuallyPeriodic (dilate g s) := by
  refine ⟨2*max s.1 s.2,1,by decide,?_⟩
  rw [(reaches_at_time hg ha hb hc).mpr ok]
  exact (dilation_fixed hg).isPeriodicPt 1

def hitCount (s : ℕ × ℕ) (a n : ℕ) : ℕ :=
  ((Ico a (a+n)).filter fun g => (step^[2*max s.1 s.2]) (dilate g s)=(g,g)).card

theorem full_period {s : ℕ × ℕ} (ha : 0<s.1) (hb : 0<s.2) (hc : Nat.Coprime s.1 s.2)
    {a : ℕ} (start : 1<a) : hitCount s a (period s) = (period s).totient := by
  unfold hitCount
  rw [← Nat.filter_coprime_Ico_eq_totient (period s) a]
  congr 1
  apply filter_congr
  intro g hg
  exact reaches_at_time (start.trans_le (mem_Ico.mp hg).1) ha hb hc

theorem hitCount_add (s : ℕ × ℕ) (a m n : ℕ) :
    hitCount s a (m+n)=hitCount s a m + hitCount s (a+m) n := by
  unfold hitCount
  rw [← Nat.add_assoc,← Ico_union_Ico_eq_Ico (Nat.le_add_right a m) (Nat.le_add_right (a+m) n),
    filter_union,card_union_of_disjoint]
  exact (Ico_disjoint_Ico_consecutive ..).mono (filter_subset ..) (filter_subset ..)

theorem full_periods {s : ℕ × ℕ} (ha : 0<s.1) (hb : 0<s.2) (hc : Nat.Coprime s.1 s.2)
    {a : ℕ} (start : 1<a) (k : ℕ) :
    hitCount s a (k*period s)=k*(period s).totient := by
  induction k with
  | zero => simp [hitCount]
  | succ k ih =>
    rw [Nat.succ_mul,hitCount_add,ih,full_period ha hb hc (by omega),Nat.succ_mul]

theorem count_bounds {s : ℕ × ℕ} (ha : 0<s.1) (hb : 0<s.2) (hc : Nat.Coprime s.1 s.2)
    {a : ℕ} (start : 1<a) (n : ℕ) :
    n/period s*(period s).totient ≤ hitCount s a n ∧
      hitCount s a n ≤ n/period s*(period s).totient + n%period s := by
  let k := n/period s
  let r := n%period s
  have h : n=k*period s+r := by
    simpa [k,r,Nat.mul_comm,Nat.add_comm] using (Nat.mod_add_div n (period s)).symm
  have remB : hitCount s (a+k*period s) r ≤ r := by
    exact (card_filter_le ..).trans (by simp)
  have decomp := hitCount_add s a (k*period s) r
  rw [←h,full_periods ha hb hc start] at decomp
  change k*(period s).totient ≤ _ ∧ _ ≤ k*(period s).totient + r
  omega

#print axioms Arxiv.«1207.5099».DilationBasins.test_iff_coprime
#print axioms Arxiv.«1207.5099».DilationBasins.reaches_at_time
#print axioms Arxiv.«1207.5099».DilationBasins.original
#print axioms Arxiv.«1207.5099».DilationBasins.full_period
#print axioms Arxiv.«1207.5099».DilationBasins.hitCount_add
#print axioms Arxiv.«1207.5099».DilationBasins.full_periods
#print axioms Arxiv.«1207.5099».DilationBasins.count_bounds
end Arxiv.«1207.5099».DilationBasins
