import OMAReductions.R_oeis_a357741_R2_H2_R1

/-!
# The quotient-seven window in OEIS A357741

Lucas A. Brown listed the four semiprimes and checked the sequence through
8040423200947. This certificate proves the exact finite OMA reduction using
the inclusive semiprime index, with prime squares counted once. The public
A357741 research notes credit @diptobiswas with computing all 17 terms through
10^17 and @darylmartis with extending that count through 42 * 10^18.
See https://lefttosolve.com/p/oeis-a357741/agent.txt .

The left endpoint is counted by ordered prime pairs. Sieve pages of 262144 integers certify the table of prime counts at distinct integer quotients. The larger prime counts
use a cube-root partial sieve. Across the window the four possible small
factors 1, 2, 3, 5 and eight reduced classes modulo 30 give 32 disjoint
counts. The 798 cuts have exact ranks; monotonicity excludes all crossings
between them except the isolated cases checked below.

Sources: https://oeis.org/A357741 and Lucas A. Brown's semiprimemods.py,
https://github.com/lucasaugustus/oeis/blob/main/semiprimemods.py .
The sorted-pair argument and segmented sieve adapt Dmitry Golubev's
coarse endpoint proof, which credits Daniel Zagaynov for the least-prime
argument: https://github.com/lefttosolve2/open-math-agents/pull/220861 .
The population count and wheel marking adapt @irreg's A366274 certificate:
https://github.com/lefttosolve2/open-math-agents/blob/c0f0f1b365cebb115d11f240f6aca0b7cbae8a65/proofs/oeis-a366274.R1.H2.R1.H2.R1.H2.lean .
The sieve attribution and license appear with its code.
-/

namespace OMA.SemiprimeSeven
open OMA.S_oeis_a357741

/-- The segmented sieve detects exactly one prime factor at most B, counted with multiplicity. -/
def oneSmall (B n : ℕ) : Prop :=
  ∃ p ≤ B, p.Prime ∧ p ∣ n ∧ ¬ p*p ∣ n ∧
    ∀ r ≤ B, r.Prime → r ∣ n → r = p

/-- The second case only requires products of primes in the short interval [L/B,B]. -/
theorem band_semiprime {B L n : ℕ} (hB : B < n) (hL : L ≤ n)
    (hN : n < (B+1)^2) :
    IsSemiprime n ↔ oneSmall B n ∨
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ L / B ≤ p ∧ p ≤ q ∧ q ≤ B ∧ n = p*q := by
  constructor
  · rintro ⟨p, q, hp, hq, eq⟩
    have sorted : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ n=p*q := by
      rcases le_total p q with h|h
      · exact ⟨p,q,hp,hq,h,eq⟩
      · exact ⟨q,p,hq,hp,h,eq.trans (Nat.mul_comm ..)⟩
    obtain ⟨p,q,hp,hq,hpq,rfl⟩ := sorted
    have hpB : p ≤ B := by
      by_contra! hh
      have := Nat.mul_le_mul (show B+1 ≤ p by omega) (show B+1 ≤ q by omega)
      rw [pow_two] at hN
      omega
    by_cases hqB : q ≤ B
    · right
      have hpos : 0 < B := hp.pos.trans_le hpB
      have hdiv : L / B ≤ p := Nat.le_trans (Nat.div_le_div_right hL)
        (Nat.le_of_mul_le_mul_right (by
          calc (p*q / B)*B ≤ p*q := Nat.div_mul_le_self ..
               _ ≤ p*B := Nat.mul_le_mul_left _ hqB) hpos)
      exact ⟨p,q,hp,hq,hdiv,hpq,hqB,rfl⟩
    · left
      refine ⟨p,hpB,hp,dvd_mul_right ..,?_,?_⟩
      · intro hs
        have hd := Nat.dvd_of_mul_dvd_mul_left hp.pos hs
        exact hqB (((Nat.prime_dvd_prime_iff_eq hp hq).mp hd) ▸ hpB)
      · intro r hrB hr hd
        rcases hr.dvd_mul.mp hd with h|h
        · exact (Nat.prime_dvd_prime_iff_eq hr hp).mp h
        · exact False.elim (hqB (((Nat.prime_dvd_prime_iff_eq hr hq).mp h) ▸ hrB))
  · rintro (⟨p,hpB,hp,⟨m,rfl⟩,hpow,honly⟩ | ⟨p,q,hp,hq,_,_,_,heq⟩)
    · have hm : 1 < m := by
        by_contra! hm
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
        · simp at hB
        · simp at hB
          omega
      refine ⟨p,m,hp,?_,rfl⟩
      by_contra hc
      have hf := Nat.minFac_prime (by omega : m ≠ 1)
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hc
      have hmp : m ≤ p*m := Nat.le_mul_of_pos_left _ hp.pos
      have hfB : m.minFac ≤ B := by
        by_contra! hgt
        have := Nat.pow_le_pow_left (show B+1 ≤ m.minFac by omega) 2
        omega
      have hd := Nat.minFac_dvd m
      have heq := honly m.minFac hfB hf (hd.trans (dvd_mul_left ..))
      exact hpow (Nat.mul_dvd_mul_left p (heq ▸ hd))
    · exact ⟨p,q,hp,hq,heq⟩

def stage (p x : ℕ) : Finset ℕ :=
  (Finset.Icc 2 x).filter fun n => n.Prime ∨ p ≤ n.minFac

theorem mem_stage {p x n : ℕ} :
    n ∈ stage p x ↔ 2 ≤ n ∧ n ≤ x ∧ (n.Prime ∨ p ≤ n.minFac) := by
  simp only [stage, Finset.mem_filter, Finset.mem_Icc, and_assoc]

theorem stage_mono_bound {p x y : ℕ} (h : x ≤ y) : stage p x ⊆ stage p y := by
  intro n hn
  exact mem_stage.mpr ⟨(mem_stage.mp hn).1,(mem_stage.mp hn).2.1.trans h,(mem_stage.mp hn).2.2⟩

theorem stage_mono_prime (p x : ℕ) : stage (p+1) x ⊆ stage p x := by
  intro n hn
  obtain ⟨hn,hx,hh⟩ := mem_stage.mp hn
  exact mem_stage.mpr ⟨hn,hx,hh.imp_right (by omega)⟩

theorem minFac_prime_mul {p m : ℕ} (hp : p.Prime) (hm : p ≤ m)
    (hrough : p ≤ m.minFac) : (p*m).minFac = p := by
  have h2 := hp.two_le
  have hpos : 1 < p*m := by nlinarith
  have hr := Nat.minFac_prime (by omega : p*m ≠ 1)
  apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right ..))
  rcases hr.dvd_mul.mp (Nat.minFac_dvd (p*m)) with hd|hd
  · exact ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd).ge
  · exact hrough.trans (Nat.minFac_le_of_dvd hr.two_le hd)

/-- The values discarded at prime p correspond bijectively to the surviving
cofactors between p and x/p. Both endpoints are inclusive. -/
theorem stage_removed {p x : ℕ} (hp : p.Prime) :
    stage p x \ stage (p+1) x =
      ((stage p (x/p) \ stage p (p-1)).image (p * ·)) := by
  classical
  ext n
  simp only [Finset.mem_sdiff, Finset.mem_image, mem_stage]
  constructor
  · rintro ⟨⟨h2,hx,hh⟩,hn⟩
    have hnp : ¬ n.Prime := fun h => hn ⟨h2,hx,.inl h⟩
    have hfac : n.minFac = p := by
      rcases hh with hh|hh
      · exact (hnp hh).elim
      · by_contra ne
        exact hn ⟨h2,hx,.inr (by omega)⟩
    have hd : p ∣ n := hfac ▸ Nat.minFac_dvd n
    have hm : p ≤ n/p := by simpa [hfac] using Nat.minFac_le_div (by omega) hnp
    have h2m := hp.two_le.trans hm
    have hr := Nat.minFac_prime (by omega : n/p ≠ 1)
    have hprod := Nat.mul_div_cancel' hd
    have hrough : p ≤ (n/p).minFac := by
      have hrd := (Nat.minFac_dvd (n/p)).trans (dvd_mul_left (n/p) p)
      rw [hprod] at hrd
      simpa [hfac] using Nat.minFac_le_of_dvd hr.two_le hrd
    exact ⟨n/p,⟨⟨h2m,Nat.div_le_div_right hx,.inr hrough⟩,by rintro ⟨_,h,_⟩; omega⟩,hprod⟩
  · rintro ⟨m,⟨⟨hm2,hmx,hh⟩,hn⟩,rfl⟩
    have hpm : p ≤ m := by
      by_contra! ne
      exact hn ⟨hm2,by omega,hh⟩
    have hrough : p ≤ m.minFac := hh.elim (fun h => h.minFac_eq.symm ▸ hpm) id
    have hf := minFac_prime_mul hp hpm hrough
    have hp2 := hp.two_le
    have h2 : 2 ≤ p*m := by nlinarith
    have hle : p*m ≤ x := by
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hmx
    have hnp : ¬ (p*m).Prime := by
      intro h
      have := hf.symm.trans h.minFac_eq
      nlinarith
    refine ⟨⟨h2,hle,.inr hf.ge⟩,?_⟩
    rintro ⟨_,_,hp'|hh'⟩
    · exact hnp hp'
    · omega

theorem stage_count_step {p x : ℕ} (hp : p.Prime) (hpx : p*p ≤ x) :
    (stage (p+1) x).card =
      (stage p x).card - ((stage p (x/p)).card - (stage p (p-1)).card) := by
  have key := congrArg Finset.card (stage_removed (x := x) hp)
  rw [Finset.card_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he),
    Finset.card_sdiff_of_subset (stage_mono_prime p x),
    Finset.card_sdiff_of_subset (stage_mono_bound (show p-1 ≤ x/p by
      have := (Nat.le_div_iff_mul_le hp.pos).mpr hpx
      omega))] at key
  have hle := Finset.card_le_card (stage_mono_prime p x)
  omega

theorem stage_finished {p x : ℕ} (h : x < p*p) :
    (stage p x).card = Nat.primeCounting x := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext n
  rw [mem_stage, Nat.mem_primesLE]
  constructor
  · rintro ⟨h2, hx, hh⟩
    refine ⟨hx,?_⟩
    rcases hh with hp|hf
    · exact hp
    · by_contra hc
      have hle := Nat.minFac_sq_le_self (by omega : 0 < n) hc
      have hpp := Nat.mul_le_mul hf hf
      rw [pow_two] at hle
      omega
  · rintro ⟨hx,hp⟩
    exact ⟨hp.two_le,hx,.inl hp⟩

open Classical in
/-- The published counting convention includes the endpoint and counts a square of a prime once. -/
theorem rank_as_filter (x : ℕ) :
    semiprimeIndex x = ((Finset.range (x+1)).filter IsSemiprime).card := by
  classical
  have he : {n : ℕ | n ≤ x ∧ IsSemiprime n} =
      (↑((Finset.range (x+1)).filter IsSemiprime) : Set ℕ) := by
    ext n
    simp
  rw [semiprimeIndex,he,Set.ncard_coe_finset]

theorem rank_increases : Monotone semiprimeIndex := by
  classical
  intro x y h
  rw [rank_as_filter,rank_as_filter]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))

open Classical in
theorem rank_next (x : ℕ) :
    semiprimeIndex (x+1) = semiprimeIndex x + if IsSemiprime (x+1) then 1 else 0 := by
  classical
  rw [rank_as_filter,rank_as_filter,Finset.range_add_one,Finset.filter_insert]
  split_ifs <;> simp_all

/-- Once the rank interval lies strictly on one side of the diagonal, the whole block is settled. -/
theorem no_fixed_in_interval {u v q : ℕ} (hu : u ≤ 7*q) (hv : 7*q ≤ v)
    (h : v < 7*semiprimeIndex u ∨ 7*semiprimeIndex v < u) :
    semiprimeIndex (7*q) ≠ q := by
  have hlo := rank_increases hu
  have hhi := rank_increases hv
  omega


theorem stage_skip {p x : ℕ} (hp : ¬ p.Prime) : stage p x = stage (p+1) x := by
  apply Finset.Subset.antisymm _ (stage_mono_prime p x)
  intro n hn
  obtain ⟨h2,hx,hh⟩ := mem_stage.mp hn
  refine mem_stage.mpr ⟨h2,hx,hh.imp_right (fun hf => ?_)⟩
  have ne : n.minFac ≠ p := fun h => hp (h ▸ Nat.minFac_prime (by omega : n ≠ 1))
  omega

/-- Composite survivors with smallest factor p; the upper and lower prime counts
use the same inclusive convention as the public reduction. -/
def dropped (p x : ℕ) : ℕ :=
  if p.Prime ∧ p*p ≤ x then (stage p (x/p)).card - Nat.primeCounting (p-1) else 0

theorem stage_balance (p x : ℕ) :
    (stage p x).card = (stage (p+1) x).card + dropped p x := by
  by_cases hp : p.Prime
  · by_cases hpx : p*p ≤ x
    · have h2 := hp.two_le
      have hsq : p-1 < p*p := by nlinarith [Nat.sub_le p 1]
      have eql := congrArg Finset.card (stage_removed (x := x) hp)
      rw [Finset.card_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he),
        Finset.card_sdiff_of_subset (stage_mono_prime p x),
        Finset.card_sdiff_of_subset (stage_mono_bound (show p-1 ≤ x/p by
          have := (Nat.le_div_iff_mul_le hp.pos).mpr hpx
          omega)), stage_finished hsq] at eql
      have hmono := Finset.card_le_card (stage_mono_prime p x)
      unfold dropped
      rw [if_pos (And.intro hp hpx)]
      omega
    · have hlt : x < (p+1)*(p+1) := by nlinarith
      simp [dropped,hpx,stage_finished (lt_of_not_ge hpx), stage_finished hlt]
  · rw [stage_skip hp]
    simp [dropped,hp]

theorem stage_telescope (p k x : ℕ) :
    (stage p x).card = (stage (p+k) x).card +
      ∑ i ∈ Finset.range k, dropped (p+i) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, stage_balance (p+k) x, Nat.add_succ]
    ac_rfl

/-- Reverse a completed sieve from a certified prime-counting function, with
one contribution for each possible least factor. -/
theorem reverse_sieve {p b x : ℕ} (hpb : p ≤ b) (hx : x < b*b) :
    (stage p x).card = Nat.primeCounting x +
      ∑ i ∈ Finset.range (b-p), dropped (p+i) x := by
  have h := stage_telescope p (b-p) x
  simpa only [Nat.add_sub_of_le hpb, stage_finished hx] using h


/-- Sum over possible least factors, including the square at the upper endpoint. -/
def factorSum (a x : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range (x.sqrt + 1 - a), f (a+i)

theorem stage_expansion (a x : ℕ) :
    (stage a x).card = Nat.primeCounting x + factorSum a x (fun p => dropped p x) := by
  by_cases ha : a ≤ x.sqrt+1
  · exact reverse_sieve ha (Nat.lt_succ_sqrt x)
  · have ha' : x.sqrt+1 ≤ a := by omega
    have hsq := (Nat.lt_succ_sqrt x).trans_le (Nat.mul_le_mul ha' ha')
    simp [factorSum,Nat.sub_eq_zero_of_le ha',stage_finished hsq]

def pairTerm (pi : ℕ → ℕ) (p x : ℕ) : ℕ :=
  if p.Prime ∧ p*p ≤ x then pi (x/p) - pi (p-1) else 0

def pairSum (pi : ℕ → ℕ) (a x : ℕ) : ℕ := factorSum a x (fun p => pairTerm pi p x)

theorem stage_cube {a x : ℕ} (hx : x < a^3) :
    (stage a x).card = Nat.primeCounting x + pairSum Nat.primeCounting a x := by
  rw [stage_expansion]
  unfold pairSum factorSum
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let p := a+i
  change dropped p x = pairTerm Nat.primeCounting p x
  by_cases hp : p.Prime ∧ p*p ≤ x
  · have hxp : x/p < p*p := (Nat.div_lt_iff_lt_mul hp.1.pos).mpr (by
      calc x < a^3 := hx
           _ ≤ p^3 := Nat.pow_le_pow_left (by dsimp [p]; omega) 3
           _ = _ := by ring)
    simp [dropped,pairTerm,hp,stage_finished hxp]
  · simp [dropped,pairTerm,hp]

def tripleTerm (pi : ℕ → ℕ) (p x : ℕ) : ℕ :=
  if p.Prime ∧ p*p ≤ x then pairSum pi p (x/p) else 0

/-- At the fourth-root cutoff, the only composite survivors have two or three
prime factors. This computes their count using prime counts at smaller arguments. -/
theorem stage_fourth {a x : ℕ} (hx : x < a^4) :
    (stage a x).card = Nat.primeCounting x + pairSum Nat.primeCounting a x +
      factorSum a x (fun p => tripleTerm Nat.primeCounting p x) := by
  rw [stage_expansion]
  unfold pairSum factorSum
  rw [Nat.add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let p := a+i
  change dropped p x = pairTerm Nat.primeCounting p x + tripleTerm Nat.primeCounting p x
  by_cases hp : p.Prime ∧ p*p ≤ x
  · have hsmall : x/p < p^3 := (Nat.div_lt_iff_lt_mul hp.1.pos).mpr (by
      calc x < a^4 := hx
           _ ≤ p^4 := Nat.pow_le_pow_left (by dsimp [p]; omega) 4
           _ = _ := by ring)
    have hlo : p-1 ≤ x/p := by
      have := (Nat.le_div_iff_mul_le hp.1.pos).mpr hp.2
      omega
    have hmono := Nat.monotone_primeCounting hlo
    simp only [dropped,pairTerm,tripleTerm,if_pos hp,stage_cube hsmall]
    omega
  · simp [dropped,pairTerm,tripleTerm,hp]


def wheelOK (n : ℕ) : Prop := n.Coprime 30030

instance (n : ℕ) : Decidable (wheelOK n) := inferInstanceAs (Decidable (n.Coprime 30030))

private theorem wheel_small (p : Fin 17) : p.val.Prime → p.val ∣ 30030 := by
  revert p
  decide

private theorem wheel_prime_bound {p : ℕ} (hp : p.Prime) (hd : p ∣ 30030) : p < 17 := by
  change p ∣ 2*3*5*7*11*13 at hd
  simp only [hp.dvd_mul] at hd
  rcases hd with ((((h|h)|h)|h)|h)|h <;> have := Nat.le_of_dvd (by decide) h <;> omega

theorem wheel_iff {n : ℕ} (hn : 2 ≤ n) : wheelOK n ↔ 17 ≤ n.minFac := by
  constructor
  · intro h
    by_contra! ht
    have hfac := Nat.minFac_prime (by omega : n ≠ 1)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨n.minFac,hfac,Nat.minFac_dvd _,wheel_small ⟨_,ht⟩ hfac⟩) h
  · intro hg
    by_contra h
    obtain ⟨p,hp,hnp,hmp⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have := wheel_prime_bound hp hmp
    have := Nat.minFac_le_of_dvd hp.two_le hnp
    omega

theorem wheel_period (n : ℕ) : wheelOK (30030+n) ↔ wheelOK n := by
  unfold wheelOK
  rw [Nat.add_coprime_iff_right (dvd_refl _)]

theorem wheel_count_block (n : ℕ) :
    Nat.count wheelOK n = n / 30030 * Nat.count wheelOK 30030 +
      Nat.count wheelOK (n % 30030) := by
  have shift (k : ℕ) : Nat.count wheelOK (30030+k) =
      Nat.count wheelOK 30030 + Nat.count wheelOK k := by
    simp only [Nat.count_add,wheel_period]
  have blocks (q r : ℕ) : Nat.count wheelOK (q*30030+r) =
      q*Nat.count wheelOK 30030 + Nat.count wheelOK r := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul,Nat.succ_mul,show q*30030+30030+r=30030+(q*30030+r) by omega,
        shift,ih]
      omega
  have h := blocks (n/30030) (n%30030)
  rwa [Nat.div_add_mod'] at h


theorem stage_wheel (x : ℕ) :
    (stage 17 x).card = Nat.primeCounting (min x 16) + (Nat.count wheelOK (x+1) - 1) := by
  cases x with
  | zero => decide
  | succ x =>
    let W := ((Finset.range (x+2)).filter wheelOK).erase 1
    let P := Nat.primesLE (min (x+1) 16)
    have hW {n : ℕ} : n ∈ W ↔ 2 ≤ n ∧ n ≤ x+1 ∧ wheelOK n := by
      simp only [W,Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
      have nz (h : wheelOK n) : n ≠ 0 := by
        rintro rfl
        exact (by decide : ¬wheelOK 0) h
      constructor <;> rintro ⟨a,b,c⟩ <;> have hne := nz c <;> exact ⟨by omega,by omega,c⟩
    have hP {n : ℕ} : n ∈ P ↔ n ≤ x+1 ∧ n ≤ 16 ∧ n.Prime := by
      simp [P,Nat.mem_primesLE,and_assoc]
    have heq : stage 17 (x+1) = P ∪ W := by
      ext n
      rw [mem_stage,Finset.mem_union,hP,hW]
      constructor
      · rintro ⟨h2,hx,hp|hr⟩
        · by_cases small : n ≤ 16
          · exact .inl ⟨hx,small,hp⟩
          · exact .inr ⟨h2,hx,(wheel_iff h2).mpr (by rw [hp.minFac_eq]; omega)⟩
        · exact .inr ⟨h2,hx,(wheel_iff h2).mpr hr⟩
      · rintro (⟨hx,_,hp⟩|⟨h2,hx,hw⟩)
        · exact ⟨hp.two_le,hx,.inl hp⟩
        · exact ⟨h2,hx,.inr ((wheel_iff h2).mp hw)⟩
    have dis : Disjoint P W := by
      apply Finset.disjoint_left.mpr
      intro n hn hw
      obtain ⟨_,hlt,hp⟩ := hP.mp hn
      obtain ⟨h2,_,hcop⟩ := hW.mp hw
      have hf := (wheel_iff h2).mp hcop
      rw [hp.minFac_eq] at hf
      omega
    have one : 1 ∈ (Finset.range (x+2)).filter wheelOK := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by decide⟩
    rw [heq,Finset.card_union_of_disjoint dis,Nat.primesLE_card_eq_primeCounting]
    simp only [W,Finset.card_erase_of_mem one,← Nat.count_eq_card_filter_range]

end OMA.SemiprimeSeven

namespace OMA.SemiprimeSeven
namespace Wheel

def allBlock (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => f a
  | d+1, a => allBlock f d a && allBlock f d (a+2^d)

theorem allBlock_spec (f : ℕ → Bool) (d a : ℕ) (ok : allBlock f d a = true) :
    ∀ i, a ≤ i → i < a+2^d → f i = true := by
  induction d generalizing a with
  | zero =>
    intro i hl hu
    have : i = a := by simpa using (show i=a by simp at hu; omega)
    exact this ▸ ok
  | succ d ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    intro i lo hi
    by_cases mid : i < a+2^d
    · exact ih a left i lo mid
    · exact ih (a+2^d) right i (by omega) (by rw [pow_succ] at hi; omega)

def lookupWord (k : ℕ) : ℕ :=
(if k < 29 then (if k < 14 then (if k < 7 then (if k < 3 then (if k < 1 then 0x71b6e46dc6db91b4db4936db6db72492d92591b71b6e491c9249246db6d34926db71b49b6db91b72492491c92491b6e46dc6db91b7246dc91b6db71b6db4936db71b6e46dc92492496491c6db6db72492db64b6496d92491c92491b6e46dc91b92472492db649249649246dc6db72492d925b6ddb6badb65924b6dbad92db65b6d96d92db65b6db6492db6eb64b6d96d92db6ddb6df6db6b6eb64b6492db65b6db6d96db659249249646e491c9247246db6d36db6d24db4934894924db6e491b else (if k < 2 then 0x6db4936d26d229224a48949228925224a48929225224a4894924d249349248928925248a4924db49b6dc6db6db6db4936d26db4db4924894924db6e46dc6d26d22524936d24924db6d349248928925224124929224924a4924924db4936d26d24db6db6d26db4db6e46dc6db91b49b4936db6db71b6db6db6d24d249b4936db4db6db6d36db6db71b4936d26db4db4924936db4d249b6dc6d26d249b4936d24924d24922494924d249b48a4924924924934924924d24936db91b4db4924936db else 0x4934926db4db6db6d24924db6db4936d26d225224124949229249b6db6d24d225224a49229249248a2492492924934894922922524936db4db6db6dc91b91b49b48a4894924d249b4926db71b6e46dc91b6db6e492592491b71b6dc6d26db4db49248a24929249b4936db91b4db6d36d26db4d249b49248928925224a48949249248a24948929249b4926db4db49b6d349229249b4936db91b7246d36d26db71b6e46dc91b71b49b4936d26db6db6d36db6d24db6e46d26db7246db6d34926db)) else (if k < 5 then (if k < 4 then 0x6db92472492491c6db71b6db6dc6db9246e46d36d26db4db6e46db91b72492db65b64b6d924925924b6dbad92d924b6472492491c6db71b6e492591b92496d91c91b6db4db6db6dc91b71b49b4936db9246db6dc6db6d24db49b6db91b72492db65924924924925b64b6d96d925b649247249246dc91b72492d91c91b92471b6dc92491b71b49b6db91b4db6e491c6db6db6db6dc91b92472492491b9247249246dc91b71b49b6d36d26db4db6dc6db6d24db49b4936db4db6db6d36db6d2492 else 0x91b7246db6dc6db4d249224a4926d24db6dc92492471b6e492591b72492d91c91b92472491c6db9249646e491b91b72492db6eb6db649246dc6db92472492491b92471b6db6dc6d24db49b6d36db6db4db6d34926d24d249b4936db7246db6dc924b649246dc6db91b4db6db6d24922924924934926db49b48a49249229248a4926d24d225224124929249b6dc6db6db71b6dc924b6472492492492471b6db6dc6d26db6e491c91b6db72492d924b6dbad92d91c91b7246db6dc6db6db71b6dc) else (if k < 6 then 0x4db49b6d36db91b6db6dc6d26d24db6e49249247249246dc6db71b49b6d36db6db4db6dc92491b7246e491c91b72492db65924b6dbad92591b91b7246db6db6db71b6e4925924b646e4925b6492496492492492496d92d91c91b4db6e4925924b6496492591b91b7246db6dc9249649246dc6db9246e491c91b6db71b6e492491b72492d925b649246e491c6db91b71b4934926d24db4924934922892524934926d24db6d36db6db4d24924926d24db49b4936d249249b6d34926d24db49b6db else 0x4924936db6d24db6dc6d26db4db49b6d24924d249224a4926d249b4936db6db4db6e46db92496492db65b649246db6d36db91b724925924b647246e4925b6dbadb76b6eb64b6496d91c9249247249246db9249646e4925b649246e491c92491b7246e46d26d24db49b6d34924d249b4936d26d24db4936db92471b6db4934924db49b6d36d26db6db6d36db91b7246e491b91b4db49b6d36db91b6db4934894924db48a4926db4d249b4934924d22524936d26db4db6d36db91b7246e46d26db))) else (if k < 10 then (if k < 8 then 0x91c6db6db7246dc91b92496d92491c92471b6e4925b6ddad96d925b649249649246db6d24db6e491c924b6d92491c9249249646e491b9247246e491c92491b6e46dc6d26db4db4936d26db71b6db6dc91b71b6e491c92492472491c6db6db71b6e491b9247246db6dc92492492d92591b91b4db6e491b6db7249246dc6d24db6e491c92492471b6d36db6db71b49b6d36d24db6db6d36db6db6e46dc91b91b4db49b6db6db724924925924b6492d91c92492496491c6db6db7246e491c91b4db else (if k < 9 then 0xb6db6496492d924b6d96d92491c9249249246dc91b91b4db6d36db92472492d92591b71b6e46dc924b6dbadb65b6db6496db76b65b6d96db6db659249249246dc924b647246db6db92496492db6eb64b646e46dc92492496491c92492496492d91c9247246db6dc6db6db71b6dc91b91b4db6e491b92496492d925b6ddad92d925b6492496492d92491b71b6e46d36db4db4924934926db71b6dc924b647246db6d36db4db6e46dc6d26d249b6dc91b6db71b6db4926db71b6e46dc924b6d924 else 0x6db71b49b4936d229249b6dc6db91b6db6dc91b9247246e491b6db7249246dc924b6492d91c91b92471b6dc6db6d24d249b4936d24db6db6d34926db71b6dc6db92472492491c6db72492d925b64b6492d925b64b6d96492d924b6496d92d925b6492492492592491b724925924b6dbb6b6db6592496db6d925b64b647246dc91b92496492db6db6496d92d925b6ddb6db6daeb6db6496492db64b6d96d92db6eb6d96db6d925b64b6dbb6b65b64b6d96492d92591b71b6e4925b6492492db6e)) else (if k < 12 then (if k < 11 then 0x7246e46dc91b7246db6dc924b6496d925924b6496db6db6592471b6db6dc91b9246e46dc9249247249246db91b7246e46d36d26db49b6dc6db6d24db49b6db91b4db6e491c92471b6db6dc6d26db7246d36d26db4db6e46dc91b71b49b6d36d26db49b6dc6db6db71b49b4926db4db6db6d36db6d249b6dc6d26db4db6d36d26db4db6db4936d24db49b48a4926db4d24936db91b71b49b4926d229249b6d34926db6db6dc6d26db4db49249249229249b6dc91b71b49b48a4926db71b6dc6db else 0x92db65b6492492db65924b649646e46d26db7246db6dc92471b6db6dc6db92472491c91b6db4db6db6dc6d24db49b6dc9249246e491c924b6dbad92d91b91b724924925924924924925924b6d96db6db6db6d96492492591b7246e46d36d24924db6d34926db71b49b6d36d24db4924934924924924934926d24db6db6d24924d249b6dc6db9246e46d36d24922924936db92496492d91c91b724924925924b649646dc924b6472492491b92472492db6eb64b6db76b65b649247249246db91b) else (if k < 13 then 0x91c91b6db71b6d36db6db7246e46db91b7246e4925924b6492db6eb64b6496d9249249249649246dc6db71b6e491c91b6db71b6dc92491b72492d91c91b4db6e491c924b649646dc6db92496d92492492471b6e46dc6db91b6e4925b6db6d964924924b6496db76b6edad96d92db65924b6496db6eb64b6496db6db6eb6d9649246dc924b646e4925b6492472492492491b7246e491c924b6d92db65924b64964925b64b6496d92db6eb6d96492d925924b6d96db65b64b6d96492492492496d else 0x924b6d96491c6db92496492db6edad96d924925b6ddadbb6b6eb64b6496d92db6492496db6d925b64b6492db6edb6db6badb76b6db6dbb6b76daedadbb6b6db65b6db6496d925b64b647246e491c6db71b6db4934926db7246dc924b6dbadb6d9249249646e491c91b6db49b6dc92491b7246e46d26db7246e491c9249649246dc6d26d24db6dc92492496db6d925b6dbad92db6edb6db6b6db65b6db6496db76b64b6472492db6eb6ddb6db6b6eb64b6496d91c9249247249249259249646e4)))) else (if k < 21 then (if k < 17 then (if k < 15 then 0x92496492492491b72492db65b6db6d92db65b6db6dbad925b64b6d96d92db65b6d96492d925b64b64724925b6492496db6d92491b71b6e46d36db6db4924936db6db7246e491b91b4db6db6d36db6db6e46dc6d26d22924936db6db71b6db6dc91b71b6e46d36db92496db6592492496d92db64b647246db6dc92491b6e4925924b647246e491b9249649246dc6db71b6e46d36db6db4d24936db92496492db65b6d96d92db65b6ddadb76b6eb6ddad96d92db6492496492d925b64b6492d91c else (if k < 16 then 0x4d249b6dc6db7246e46dc91b6db6db6d34924924d249b4926db4db4924934926db6db6dc91b91b4db48a4894924d249b6dc6db71b49b6dc92492496492592492496492d91b9247246e491c6db9249246dc924b6d96d92491b92471b6e492591b91b6e46dc91b6db71b6dc6db91b71b6e4925b6d96d92491c6db6db7246dc91b91b72492491b92471b6e46dc91b9246e46dc91b92496492492491b72492d91c92496d92491c6db6db71b4936db91b4db49b6d36db72492d92591b9246e46dc91b else 0x92d925b6496492d91c91b924964925924b6dbad92d925b6472492491c6db6d249b6dc6d26db7246db6db9247249246dc91b92492d925b64b6d96492592491b7246e46dc91b72492491c6db91b71b6dc924b6d96d92db65924724924925b64b6d92d91c924b6d96492d92491b71b6e4925b6492492db6592491b71b6dc91b92472492491c9247249246dc924b6496db65b64b6d96db76b6db649646e46dc92492492491c92492496492d91b92472492491c6db4db6db4936d26d229248a4926db)) else (if k < 19 then (if k < 18 then 0x92591b9246e46d36d26db4db6db4926d24d225248a4892922524934926d24d224a2494924db6e491c92471b6e492591b9246e491c91b6db4db6e46db9249646e46d36db924924925b6db649646dc6db91b4db6db6d36db72492492591b9247246dc924924724924925b649646e46dc91b924924925924b6dbad92d924b6496db6db6eb6db6492492591b9247246d36db6db7249246dc9249646e46dc91b92472492592491b71b6e4924b64724924925924b64924925924b6dbb6b6db64924724 else 0x6db91b4db6dc92492471b6db6db91b7246e46d36d249249b6d36db92496492d91b91b7246db6dc6db4d24924936db91b4db6d36d24924db6db6dc6db7246e491c91b6db49b6dc6db91b72492d91b91b7246db6dc924b6492d925924b6472492491b6db4d249b6dc92496db76b65b6492496db65924b649646e46dc91b7246db6dc92491b6e46dc6db92496db6db64b6d964924925b64b6d92d925b6492472491c6db91b7246e46d36d24db49b6dc6db6d24d24936db91b4db6e492492471b6e4) else (if k < 20 then 0x91b72491c92492496492d92592496492db65b6492471b6d36db91b7246e46db9247246e491c6db91b6e492591b91b7246e492492471b6db4936db71b49b6dc91b6db4d248a4924924db6e46d36d24db49b6dc6db91b6db4936d26db7246e4924924724924925924b6d92db65b64b6d96492492491b7246e491c91b7246e491c6db92496d92591b92496d924925b6d9649246dc6db9246e491c91b6db72492492491b7246e46d36db6db49b6d36db91b71b4936d26db7249249259247249246dc else 0x96db76dadb6dbadb6d92591b92492d91c924b6dbadb6592492496d92db6edad96d92db65b6db6496d925924b6d96d92db6ddb6df6db6b6eb64b6492db65b6db6d96db6db6db6dbad92db65b6d96db6db65b6db6496d925924b6472492db6592496db6d925b64b6496d91c92492471b6db6db6db71b6e491c91b6db6db6dc92492496d92d91b91b4db6e492592496db6db6eb6ddadbb6daedb6db6df6db6b6eb6dbad92db65b6ddb6b6db6edb6dadbb6dbfdaddad96d92db65924b649246dc6db))) else (if k < 25 then (if k < 23 then (if k < 22 then 0x6db6d36db4db6e46dc6d26d249b4936db92496492db6db6496492d91c92492492491c6db9249646dc91b91b4db6e4925b6d96492db6eb64b647246dc91b92496492d92492496db76b65b6ddb6b6db6eb6db6dbadb76db6ff6bb6b6db65b6dbadb76b6eb6ddad96d925b6492496492db6eb6496492d91c92492471b6dc6db9249646e4924b6496d92db65b6db6492d925b64b6496d92db649249649246dc91b71b6e46dc92492471b6dc6db6db7246e491c91b7246db6dc92492492d925b64b64 else 0x6d34924db6db6dc924b647246d36db92471b6e46dc6d24db6e46dc91b6db6e491c924b6496492db6ddb6bb6b6db6592492492d925b64b6496d91c91b92472492d925b649646e46dc91b6db71b6d34924924db6e46d26db72492491c9249249246dc91b91b4db49b6d26db4d249b4936d26db49b4936d26db72491c6db6d24d249b6dc9247246e491c6db92496d925b64b6d96d92491b92471b6e492591b91b49b6dc92492496db6d924b6496492d91c9247246e491c9249249646dc91b91b4db) else (if k < 24 then 0x92491b6db6dc91b92472492db649247249246dc92496d92d925b64b6d964925924b649646e4925b6d96db76daeb6db6492492591b9247246db6db9247249246dc91b91b49b6d36d26db4db6dc6db6db71b49b6dc92472492491c92491b71b6dc6d26db72492491b6db4db6e4925b64b646e46d36db92471b6e49249249646e4925b6492492491c6db6db71b6dc6d26db4db4924936db4db6db6dc91b9247246d36d26db71b6e49249249646e46dc91b6db6db6dc6db91b71b6e491b9247246db else 0x91b7246dc6db91b72492491b6db4db6db6dc6db9246e46d36db6db724924924b649646e46dc91b724924925b6db6dbad925924b6d96db6db6eb6d96492492591b92492d925b6492496db6d924b6dbad92d91c91b92492492592491b71b6dc6db91b4db6db6dc6db71b6db6dc6db9247246d36db6db4db6e46dc91b71b6e491c91b9246db6dc6db91b71b49b4926d24db6db6d34924892524934926db7246d36d249229249224a4924d225224a4926db71b6dc6db6d24db6e46db91b72492491c)) else (if k < 27 then (if k < 26 then 0x96492591b91b7246db6dc6db72492d925924b6472491c91b92471b6e492491b72492d91c91b9246e491c6db91b7246e46db91b7246e492592471b6e46dc6db91b72491c91b6db71b6e4925b6496d92d925b64b6d92db65b6ddadbb6b76b64b6dbb6b6db6eb6ddadb6d925b6ddad96db6edadb6d964924925b6496d92d91c91b924724925924b6496492db65b6496d92db6eb6db649246dc6db92472492491b92496db6db6eb64b6d92db6edadb6d96db65924b649646e46d36db7246db6dc924 else 0x49b6d26d24db49b6d34926db6db4936d26d24db4936db6db4d249224a24929249b6d36d26db4d24936db6d24db49b6d26d229225248a24949249224a4894924db6db6db9247249246dc6db71b49b6d36d26db4db6d36db6d24db49b48a49229225248a4926d249224a2494892924924924924db6db4936db91b49b6d36db6db4db6db6db6d24db49b48a49229249b6d34926db7246dc6d26d24db49b6dc92471b6db6dc924b646e491c91b6db71b6db6db92496db76b65b649246e4925924b64) else (if k < 28 then 0x4936db4db49248a4926d249b4934894890492524892492924924934926d249b48a49249228924124924928900924124904925248a4924924db6dc91b91b4db49b6db6db71b6db6dc6d26d249b6d36db6db71b6e46db6db71b49b6d36d229224924a4924924db6dc6d26db4db6e491c6db71b6db6dc6db91b6e46d36db92471b6e46db6db72492db65b649246db6d36db92496d92d924b647246e491c6db71b6e46dc6d26db7246d36db6db4d24924936db71b49b6dc9249246db6d36db6d24db else 0x6db4db6db6dc6db6db71b6dc91b91b7246db6d36db71b6e46dc6db9246e46dc91b6db71b6e46db6d24d249b4936db6db49248a2494924d224a4926d229224924a49228925249348948929224a4924924d249224948928925224a49249249b6d34924924db49b6db91b7246db6d36db4d249b4936d26d24db4936db6db71b6e46dc6d24db6e46d36db92471b6d34924924d225248948904925248a49248925224a2494922922524894924d249224a24004925248a49249229248a249249289252))))) else (if k < 44 then (if k < 36 then (if k < 32 then (if k < 30 then 0xb6db76daeb6db6496db76b64b6dbb6b6db6592472492d925b64b647246dc91b92471b6e46dc6db7246e46dc91b92492491c6db91b71b6e491b9247246e491c9249249246dc91b9247246d36d26db4d249b49348928900924a4894924db6d34926d24d249b4894922922492412494924924936d26d229249b6db92472492d92591b71b49b4936db6db724925b6db6496492db65b6dbb6db6daeb6db6dbad925b64b6496d924924b6dbadb76db7daddad92d925b649249649246db6db71b6e46d3 else (if k < 31 then 0x72492592491b71b6e4924b6d96db6db6edb6db6db6db7daddb6bb6db6dadb6d96db6d925b6496d92db65b6ddb6badb6edb6dadbad92d925b6496db6db6592492492db6edaddb6bb6b6db6db6d96db6db6edb6ff6b76b65b64b6dbadb6eb6db6dbb6b76b6edad96db6db6edb6dadbadb6eb64b6d96d92491b6db7249246dc924b646e46dc91b92472492d924b6496492d925b6492492491c6db91b724925924b6d96d924925b6d96db76b6edaddadbb6b65b64b6d96db76b6ddadbad92db6edad else 0x91c924b6dbadb76b65b6dbb6b6db6eb6db64964925924b6472492db64924964924925b6ddb6b76b65b6492472492d924b6496492d91c92496d924925924b64964925924b6472492491c6db4db6e492591b92492db65b649247249246db9249646e46dc91b9246db6dc6db6d24db4934926db72492491c6db4d24924936db9247246dc91b6db7249246db91b7246e491c91b9246db6dc9249249646e4924b6d96db76daeb6db6492492591b9247246dc91b924724924925b649646e491c91b924)) else (if k < 34 then (if k < 33 then 0x6db91b7246e46dc91b6db49b6dc6db91b7246dc6db91b7246db6dc6db71b6db4936db91b4db6dc91b6db71b6db6db6d24db49b4936db9246e491c6db91b71b49b6d26d24db49b6dc6db4d249224a4926db72491c91b92471b6db6dc6d24db6e491c91b6db6e4925924b649646e46db92496d924925b6db6db6d925924b6472491c92492472492492591b72492d91c924b6d96db65b6ddadbb6b76b65b6496db6db6eb6db6db6d925924b6472492492492496492492591b9246e46d36db6db724 else 0x6db71b49b6d36d249225248a4924924db49b48949229249b6d36db91b6e46dc6d26d24db6d36db9247249246dc6db7246e491c92492471b6d36db91b7246e46db91b4db6e491c6db9249246dc6d26d24db4924924922892524934924d225248a4926db71b6d36db6db7246e46d36d22922524934926d24924936d26d24db49b6db6db71b6db4934926d249b6d36d249228924a49248929249b48a48929225248a2494924d224a2494892924924934924d249b4934926d249b6dc91b92471b6db) else (if k < 35 then 0x71b6e46d36db6db72491c6db6db71b49b6d36d229224924a49249249b6dc6d26d24db49b6d24924d249b4934926db6e46d36db6db4d24936db6db71b6e491c91b4db6db6d36db91b7246dc924b647246e491b92496db76b6eb64b6db76b65b6db6d9649246db92496d92db6edad96d92491c924b6496d92591b91b7246e491c6db71b6db6dc91b91b6e46dc9249247249246db6db7246e491c91b9246e491c92491b7246e491b91b4db49b6d36db71b6db4934894924db48a4926db4d249b493 else 0x49b4936db6db71b6db4926d24d249b4936db4db49248a2492492924936d26d24db6db6dc92471b6e46dc924b646e46dc91b6db7249246db6d24db6e491c924b6d92491c6db6db71b6dc91b91b7246e491c92471b6e46dc6d26db4db6dc91b9249649246db6db71b6e491c92492492db659249249646e491b9247246db6d36db4d249b6dc6d26db4db6dc91b6db7249246dc6d24d249b6dc9249246db6d36db9249646e491b91b4db6db6d36db6db6e492591b9247246e492492496492492591b))) else (if k < 40 then (if k < 38 then (if k < 37 then 0x4936d26db71b6e46db6d24d22524936d249249b6dc92491b71b6e46d26db7246db6d36db4db6db4936d26d22924936d26db72492d925b649646e46dc92492492491c92491b71b6e46d26db4db6db6dc6db6db6db4936d26d24db48a4926db4db6e492591b71b49b6dc91b6db71b6d34924924d249b4926db7246db6dc6db6db6e4925b64b647246db6db92496492d92592496492d925b6492496492592491b71b6e46d36db4db6db6d36db9249646dc924b6d96d92491b92471b6e46dc6d26d2 else 0x4924922924924936d24d22522412402492924934924924db49b4926d22924924934924892524934926db4db4924894924db6db4936db71b49b48a48949228924a4926d24d249b4936db4db6e491c6db91b6db6dc6db9247246e491b6db4db6e46dc91b91b6e46d36d26db4d24934926d24d249b4936d22924924934926d24db6dc6d26db7246e491b6db4db6db4936d26d22524936d26db4d249b49248929225224a48929249248a24924004924a48949229225248a24929249224a4926db4db) else (if k < 39 then 0x92471b6e492591b92492d91c91b6db4db6dc6db91b71b49b6dc91b7246db6dc6db6db7246dc6db91b72492491b6db4d24924936d26db49b4936d26db4db6db6db91b7246e46d36d24db49249349248928900124948904925248a24929249249348949225224124024904924924948929225248a4926db49b6dc92491b71b4934926db4db6e491c92471b6db6dc91b92472491c91b6db4db6db4926d24d249b48a4926db4924936db6d24db49b4926d229249248a49249249249348949229248a else 0x71b6db6dc6db9246e491c924b6d96492492491b72492db65b649246e491c6db91b71b4936d26db724924925b6d9649246dc6db91b72491c91b6db4db6e492491b7246e46d36db6db49b6d36db92496492d91b91b7249249259247249246dc6db91b4db6d36db92471b6db6dc6db7246e46d36d249249b6d34926db71b49b4926db7246db6dc6db91b6db6dc6db91b4db6d36d24924d24924934924db49b6d36db6db4db6dc6db92496492d91b91b7246e4925924b649246dc924b6d96db6db64)) else (if k < 42 then (if k < 41 then 0x9246dc6d26db7246dc92492471b6db6dc6db71b49b6dc91b6db6db6dc924b6dbb6b76b64b6496d92db6eb6ddadb6db6eb64b6496d91c9249249649246dc6db71b49b6dc91b6db4db6dc92491b72492db64b647246e4925924b649246dc6db91b7246db6db6db4d249b4934924d249b6d36d24924d248a4926db7246e46dc91b4db6e491c6db91b6e46dc6d26d24db4924926db4d249224a4926db6e4925b6492471b6d36db6d24db49b4936d24db6e491c6db91b71b4936db91b7246e4925924 else 0x6dc6db91b4db49b6d24924d249b4936db71b6e46d36db6db72491c6db9249646e4925b647246db6d36db6d249b4934894924db49b6d26db71b6db4936d26d249b4936db6db4d248a2494924db49b6d36d24db49b6d36db6d24db6dc91b91b4db49b6db6db71b6e46dc6d26db6e46d36db9247249246db6db71b49b6d36d229225248a4926d24db4934894924db49b6d36db71b6e46dc6d26d249b6d36db6db4db6e46db6db71b49b6d36db92492491c92491b7246dc6d26d229249b6d36db724) else (if k < 43 then 0x6d26db4db49b6d26db4db6e492591b9246e4925b64b6dbadb6d92491b71b6e491c92496d92db6592492496d925b64b6d96d92491c92471b6e46dc6db9246e4925b6492496db6db6db6496492d91c9249246db6d36db6db71b4936d26db4db6db6d36db4db6e46dc6d26d229224a4924924d24924926d24db6e46d36db6db6db6d36db6db71b6e491b91b4db4924936db4d249b6dc91b91b4db4936d24924db6db4934924d249b6d36db6db4924934924924db6e491b91b7246db6d36db91b6e4 else 0x92472492db659247249246dc91b91b4db48a4926db4d249b6db6d24d249b4936d24924924934924924d249b4894922924924934922924924936db91b4db6d36d26db71b6e46dc6db71b49b4936db92492492592491b72492d91b9247246db6d34926db6db4936db91b4db6d36d26db71b6e46dc6db71b6e46dc91b6db71b6d36db91b71b6e46db9247246db6d349249249b6dc91b91b7246e491b92471b6e46dc91b71b49b6dc91b6db71b6d34924924db6e46d36db7246db6dc6db6db6db493)))) else (if k < 51 then (if k < 47 then (if k < 45 then 0x29249248a24928924924a24949229224a4892490492524936d24d249b48a4926db4d24934926d24d225224948929249b6d34924892524936d26db7246db6d24924db6db4936d24d249b4936d26db4d249349248929225224a4892924924934924924924936d26db72492db649247249246dc91b9246e46d36d26db71b6dc6db6d24db49b6dc91b4db6e491c6db6d24d24934926db4db4924926db7249246dc91b91b6e491c91b92472492db6db649646e46dc92472492491c92491b71b6dc6db else (if k < 46 then 0x6db6dc92491b6db4936db91b4db6e491b92471b6db6dc91b9246e46d36d26db4db6d34926d24d22524936d24db49b6dc6db91b7246dc6db92472492491b92471b6db6dc6d26db49b6d36db6db4db6db4926d24d22522412492922524936db6d24d224a4926d229249248a24904925249348949249b48a4926db4db6e4924b649646e46d36d26db6db6dc6db9249646dc6db91b4db6e492592471b6db6dc6d26db4db48a4894924db6e46db92496d92d91c91b9246db6dc6db6d24d249b4926d2 else 0x6d36db91b71b4934894924db6db6db6db4db6e4925924b646e491c92492471b6db6db6db7246e491c91b6db6e491c6db9249646dc6d26d24db4924936db4d24924934926db4db6d36d24924d24924924924db49b4936d24922524934926d24d249b6d26d24db4924934924db6db6dc6db91b4db6d36db6db4d249b6dc6d24db6e46d36d249225248a4926d24d22524926d24db49249349248925224a4926d24db6d36d249229249b6dc91b7246e46dc91b6db4db6d34926db7246e46d26d24db)) else (if k < 49 then (if k < 48 then 0x92491b724925924b647246e49259249649246dc6db91b7246d36db6db4db6e46dc6db71b6e491c91b6db49248a4926d24db49b4926d24db6e491c6db91b6e46dc6db91b7246d36db6db4d249224a4924d22524936db6db71b6d36db6d24db6e46d26d24db49b6d36db91b6db4936d26db72492db6db6d9649246dc6db7246e4925b64b6d96491c924b6496d92db65b6d96d92db65924b6492492591b92496d924924b6d9649246dc6db91b49b6d36d249229248a4924924db49b6d36db4db49b else 0x6db7246e491b92496d92491c924b6492d925b64b647246dc91b6db71b6db4936d24db6e46d36db92471b6dc6db6db71b6e491c91b7246e4925b6db6492d92591b9247246e491b92496db6d92591b91b6e4925b6db6d96db659249249646e491c92496d924925b6db6496d92591b91b72492db6492496db6d925924b6492d91c9249249649249249249646e4925b6472492491c92492496d92591b9247246e492592496492492591b91b6e46dc9249249649246db9249646e491c91b6db6db6dc) else (if k < 50 then 0x4db6e46d36db4db49248a49249249224a4926d22924924894924db6e46dc91b91b49b4936db6db72492492491b71b6e46d36db4db6db6d34924924db4936d26d22922524936db4d249b6dc91b91b49b4936d24924d24922494924d249b48a4924922524934924924d24936d26d229224924124929249b4934926d22924936d26db71b6e46db6d24d249b48a4926db49248a2494924db49b6db91b4db49b6d36db4d249b4934926d24db4936d24924d249b4936d24d249b4936db9246db6d36db else 0x6e46dc91b4db6db6dc6db6db71b6dc6d26db4db6db6d34924db6db6dc924b646e46d36d26db4d249b49248929249b6dc91b6db6db6d34926db71b6e46db9247246db6d34924db6e46dc91b92496d91c91b92471b6e4925b649646e46dc92492492491c6db6d24db6e491b92496d92db659249249246dc91b91b4db4936d26db4d249b49348929249b4936d26db71b6dc92491b71b6e491b9247246e491c6db6db6db4936d26db4db6db6d26db4db6e46dc6d24d22524936d26db72491c6db6d2))) else (if k < 55 then (if k < 53 then (if k < 52 then 0x24a48949249b6dc6db6d24db49b6db91b72492491c6db4d24924936d26db7246dc92492472492d925b6496db76b65b64b6d9649259249249646e4924b6472492db6592491b6db6dc6db9247246db6d26db4db6db4936d24db49b6d36db92472492592491b71b6e46dc92472492491c924b6492492591b92472492491b6db4db6db6dc924b646e46d36db92471b6dc92491b71b49b4936db4db6e491c6db6db71b6dc91b9247246db6db6db4db6db6dc91b91b6e491c91b92496492d924924964 else 0x91b92472491c6db91b71b49b4894924db4924936db91b6db6dc6db91b4db6e492492472492492591b7246e46d36db6db4db6dc924b649646e491c91b7249249259249249646dc6db91b72492492492496492db6eb64b6d92d925b6492496db6d924b6dbad92d91c91b72492492592491b71b6dc6db91b72492491c924964924925924b6d92d91c91b6db72492d924b6496492d925b64b6d924925924b649646dc6db91b4db6db6dc6db4d249b6dc6d26db7246d36db6db4db6db4926d24d2252) else (if k < 54 then 0x6db71b6d36db6db7246e46d36d22922524936db91b71b6dc6d26db7246db6db6db71b6db4936db91b49b6dc91b6db4db6e4924b6496db76b65b649246e491c6db91b724925924b6496d924925b6d96492d925924b6496db65b64924724924924b6496d92db6edadb6d92db65924b6496d92d91b91b7246db6dc6db4d249b4936db91b4db6dc91b92471b6db6dc6db7246e46d36d26db6e491c6db91b71b49b6d26d24db49b6dc92491b6db4934926db4db6d36d26db4d249b6dc6d24db49b6dc else 0x71b6db4926db71b49b6dc91b9246db6d36db6d24db4934894924db49b6d34924d24924936db91b7246dc9249249649246db6db7246e491c91b9246db6d36db6db7246e491b9247246e491c6db91b6db4934894924db4936db92471b6db6dc9249646e491c91b6db4db6d36db6d24db6e491b9247246e4925b6ddb6db6b6eb64b6496db6db6db6d96db6d92592496d92db65b6db6d96491c92491b7246e46d36d24db6e491c6db92492d925b64b6496d924924924724924925924b646e491c91b)) else (if k < 57 then (if k < 56 then 0xb6d92591b71b6e491c92492492db6eb6db6dbad92db6ddb6bb6b6db65b6db6db76b6eb64b64724925b6db6dbb6db6b6eb6496492d91c924b6d96491c92492496d92db65b6472492491c92492492d925924b647246e492492496492492591b91b6e46d36db6db71b6d36db6db71b6e491c9247246db6dc92491b72492591b91b4db6e491b6db71b6db4936db91b6e46d36db6db4d249b4924924d249b6d36db4db4924936db91b724925924b647246e491c6db72492d92591b91b6e491c924924 else 0xb6eb649646e46dc924b6dbadb6592492496492d91c9247246e4925924b6db6db6edaddad96d92db64b6dbadb76b6eb6ddadb76b6edadb6dbadb6eb6db6496492d91c92496d92491c6db9249646dc924b6472492491c92496492d92591b91b6e46dc91b9249649246db91b72492d925b6db6d92492592492496d925b6ddadbb6b6db65b6dbadb76b6edaddad96d925b6492496492492491b72492d925b6ddb6b6db659249249646e491b91b4db49b6dc92471b6e46dc91b92496d925b64b6dbad) else (if k < 58 then 0x91b92492d91c91b92471b6e46db91b7246e46dc91b4db6db6d36db91b72492591b92496d92491c6db4db6db6dc91b91b49b4936db92472492d92491b7246e46dc91b92492db6592491b72492db64b6d96d92db65b6d96db6d925b64b6dbb6b65b64b6d96492d925b649646e4925b6492492db6592492496492d91b92472492491c92492492d925b64b6472491c91b92472492d92591b7246e46dc92492496491c924b6496492d924b6d96db76daeb6ddb6db6b6edaddad96d924924b6d96492d else 0xdb6dc924b6dbad92d924b6472492491c6db6db6db6dc6d26db4db4924924922924924936d24d22522412402492924934924924d22524936d22924924934924924924934894924db49248924929249b4936db9246e46d36d26db4d24936db6db71b6e46dc91b4db6db6d34926d24d24936db9247246db6d26db4db6e46dc))))))

def residue (n : ℕ) : ℕ :=
  n*5760/30030 + ((lookupWord (n/512) >>> (3*(n%512))) &&& 7) - 3

def inc (n : ℕ) : Bool := decide (n ≥ 30030) ||
  decide (residue (n+1) = residue n + if wheelOK n then 1 else 0)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem allBlock_join (f : ℕ → Bool) (d a : ℕ) (l : allBlock f d a = true)
    (r : allBlock f d (a+2^d) = true) : allBlock f (d+1) a = true :=
  Bool.and_eq_true_iff.mpr ⟨l,r⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_0 : allBlock inc 9 0 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_512 : allBlock inc 9 512 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_1024 : allBlock inc 9 1024 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_1536 : allBlock inc 9 1536 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_2048 : allBlock inc 9 2048 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_2560 : allBlock inc 9 2560 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_3072 : allBlock inc 9 3072 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_3584 : allBlock inc 9 3584 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_4096 : allBlock inc 9 4096 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_4608 : allBlock inc 9 4608 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_5120 : allBlock inc 9 5120 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_5632 : allBlock inc 9 5632 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_6144 : allBlock inc 9 6144 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_6656 : allBlock inc 9 6656 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_7168 : allBlock inc 9 7168 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_7680 : allBlock inc 9 7680 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_8192 : allBlock inc 9 8192 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_8704 : allBlock inc 9 8704 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_9216 : allBlock inc 9 9216 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_9728 : allBlock inc 9 9728 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_10240 : allBlock inc 9 10240 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_10752 : allBlock inc 9 10752 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_11264 : allBlock inc 9 11264 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_11776 : allBlock inc 9 11776 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_12288 : allBlock inc 9 12288 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_12800 : allBlock inc 9 12800 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_13312 : allBlock inc 9 13312 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_13824 : allBlock inc 9 13824 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_14336 : allBlock inc 9 14336 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_14848 : allBlock inc 9 14848 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_15360 : allBlock inc 9 15360 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_15872 : allBlock inc 9 15872 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_16384 : allBlock inc 9 16384 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_16896 : allBlock inc 9 16896 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_17408 : allBlock inc 9 17408 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_17920 : allBlock inc 9 17920 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_18432 : allBlock inc 9 18432 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_18944 : allBlock inc 9 18944 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_19456 : allBlock inc 9 19456 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_19968 : allBlock inc 9 19968 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_20480 : allBlock inc 9 20480 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_20992 : allBlock inc 9 20992 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_21504 : allBlock inc 9 21504 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_22016 : allBlock inc 9 22016 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_22528 : allBlock inc 9 22528 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_23040 : allBlock inc 9 23040 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_23552 : allBlock inc 9 23552 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_24064 : allBlock inc 9 24064 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_24576 : allBlock inc 9 24576 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_25088 : allBlock inc 9 25088 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_25600 : allBlock inc 9 25600 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_26112 : allBlock inc 9 26112 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_26624 : allBlock inc 9 26624 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_27136 : allBlock inc 9 27136 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_27648 : allBlock inc 9 27648 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_28160 : allBlock inc 9 28160 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_28672 : allBlock inc 9 28672 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_29184 : allBlock inc 9 29184 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_29696 : allBlock inc 9 29696 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_30208 : allBlock inc 9 30208 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_30720 : allBlock inc 9 30720 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_31232 : allBlock inc 9 31232 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_31744 : allBlock inc 9 31744 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_32256 : allBlock inc 9 32256 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inc_all : allBlock inc 15 0 = true := (allBlock_join inc 14 0 (allBlock_join inc 13 0 (allBlock_join inc 12 0 (allBlock_join inc 11 0 (allBlock_join inc 10 0 (allBlock_join inc 9 0 inc_0 inc_512) (allBlock_join inc 9 1024 inc_1024 inc_1536)) (allBlock_join inc 10 2048 (allBlock_join inc 9 2048 inc_2048 inc_2560) (allBlock_join inc 9 3072 inc_3072 inc_3584))) (allBlock_join inc 11 4096 (allBlock_join inc 10 4096 (allBlock_join inc 9 4096 inc_4096 inc_4608) (allBlock_join inc 9 5120 inc_5120 inc_5632)) (allBlock_join inc 10 6144 (allBlock_join inc 9 6144 inc_6144 inc_6656) (allBlock_join inc 9 7168 inc_7168 inc_7680)))) (allBlock_join inc 12 8192 (allBlock_join inc 11 8192 (allBlock_join inc 10 8192 (allBlock_join inc 9 8192 inc_8192 inc_8704) (allBlock_join inc 9 9216 inc_9216 inc_9728)) (allBlock_join inc 10 10240 (allBlock_join inc 9 10240 inc_10240 inc_10752) (allBlock_join inc 9 11264 inc_11264 inc_11776))) (allBlock_join inc 11 12288 (allBlock_join inc 10 12288 (allBlock_join inc 9 12288 inc_12288 inc_12800) (allBlock_join inc 9 13312 inc_13312 inc_13824)) (allBlock_join inc 10 14336 (allBlock_join inc 9 14336 inc_14336 inc_14848) (allBlock_join inc 9 15360 inc_15360 inc_15872))))) (allBlock_join inc 13 16384 (allBlock_join inc 12 16384 (allBlock_join inc 11 16384 (allBlock_join inc 10 16384 (allBlock_join inc 9 16384 inc_16384 inc_16896) (allBlock_join inc 9 17408 inc_17408 inc_17920)) (allBlock_join inc 10 18432 (allBlock_join inc 9 18432 inc_18432 inc_18944) (allBlock_join inc 9 19456 inc_19456 inc_19968))) (allBlock_join inc 11 20480 (allBlock_join inc 10 20480 (allBlock_join inc 9 20480 inc_20480 inc_20992) (allBlock_join inc 9 21504 inc_21504 inc_22016)) (allBlock_join inc 10 22528 (allBlock_join inc 9 22528 inc_22528 inc_23040) (allBlock_join inc 9 23552 inc_23552 inc_24064)))) (allBlock_join inc 12 24576 (allBlock_join inc 11 24576 (allBlock_join inc 10 24576 (allBlock_join inc 9 24576 inc_24576 inc_25088) (allBlock_join inc 9 25600 inc_25600 inc_26112)) (allBlock_join inc 10 26624 (allBlock_join inc 9 26624 inc_26624 inc_27136) (allBlock_join inc 9 27648 inc_27648 inc_28160))) (allBlock_join inc 11 28672 (allBlock_join inc 10 28672 (allBlock_join inc 9 28672 inc_28672 inc_29184) (allBlock_join inc 9 29696 inc_29696 inc_30208)) (allBlock_join inc 10 30720 (allBlock_join inc 9 30720 inc_30720 inc_31232) (allBlock_join inc 9 31744 inc_31744 inc_32256))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem residue_count (n : ℕ) (hn : n ≤ 30030) :
    Nat.count wheelOK n = residue n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hh := allBlock_spec inc 15 0 inc_all n (Nat.zero_le _) (by norm_num; omega)
    simp [inc,show ¬n ≥ 30030 by omega] at hh
    rw [Nat.count_succ,ih (by omega),hh]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem full : Nat.count wheelOK 30030 = 5760 := (residue_count _ le_rfl).trans (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rough (x : ℕ) : ℕ := (x+1)/30030*5760 + residue ((x+1)%30030)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem rough_correct (x : ℕ) : rough x = Nat.count wheelOK (x+1) := by
  rw [wheel_count_block,full,residue_count _ (Nat.mod_lt _ (by decide : 0 < 30030)).le]
  rfl

end Wheel
end OMA.SemiprimeSeven

/-! The segmented prime sieve below comes from the A357741 endpoint proof (OMA #220861),
via the A263001/A262999 formalizations and Neal Patel’s A262995Refutation.

MIT License

Copyright (c) 2026 Neal Patel

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace A357741Sieve

/-! ## Bitmask of the multiples of `d` -/

/-- `m ||| (m <<< s)`. -/
def dbl (s m : ℕ) : ℕ := m ||| (m <<< s)

/-- The bitmask of the multiples of `d` below `d * 2 ^ t`, built by doubling. -/
def multMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => dbl (d * 2 ^ t) (multMask d t)

theorem testBit_multMask {d : ℕ} (hd : 0 < d) (t i : ℕ) :
    (multMask d t).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ t := by
  induction t generalizing i with
  | zero =>
    rw [multMask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨hdvd, hlt⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  | succ t ih =>
    rw [multMask, dbl, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_iff, ih, ih]
    have hs : d ∣ d * 2 ^ t := dvd_mul_right d _
    have hpow : d * 2 ^ (t + 1) = d * 2 ^ t + d * 2 ^ t := by ring
    rw [hpow]
    constructor
    · rintro (⟨hdvd, hlt⟩ | ⟨hle, hdvd, hlt⟩)
      · exact ⟨hdvd, by omega⟩
      · refine ⟨?_, by omega⟩
        have h := Nat.dvd_add hdvd hs
        rwa [Nat.sub_add_cancel hle] at h
    · rintro ⟨hdvd, hlt⟩
      by_cases hle : d * 2 ^ t ≤ i
      · right
        exact ⟨hle, Nat.dvd_sub hdvd hs, by omega⟩
      · left
        exact ⟨hdvd, by omega⟩

/-- The bits of `B` not in `M`. -/
def clear (B M : ℕ) : ℕ := B ^^^ (B &&& M)

theorem testBit_clear (B M i : ℕ) :
    (clear B M).testBit i = (B.testBit i && !M.testBit i) := by
  rw [clear, Nat.testBit_xor, Nat.testBit_land]
  cases B.testBit i <;> cases M.testBit i <;> rfl

/-! ## A windowed sieve of Eratosthenes on bitmasks -/

/-- The number of doublings after which `d * 2 ^ t` exceeds `S`. -/
def tB (S d : ℕ) : ℕ := Nat.log2 (S / d) + 1

theorem lt_mul_two_pow_tB {S d : ℕ} (hd : 0 < d) : S < d * 2 ^ tB S d := by
  have h1 : S / d < 2 ^ tB S d := Nat.lt_log2_self
  have h2 : S < d * (S / d + 1) := Nat.lt_mul_div_succ S hd
  calc S < d * (S / d + 1) := h2
    _ ≤ d * 2 ^ tB S d := Nat.mul_le_mul_left d h1

/-- The least multiple of `d` that is at least `max lo (2 * d)`. -/
def firstMult (lo d : ℕ) : ℕ := (max lo (2 * d) + d - 1) / d * d

theorem dvd_firstMult (lo d : ℕ) : d ∣ firstMult lo d := Dvd.intro_left _ rfl

theorem le_firstMult {lo d : ℕ} (hd : 0 < d) : max lo (2 * d) ≤ firstMult lo d := by
  set m := max lo (2 * d)
  have hdm := Nat.div_add_mod (m + d - 1) d
  have hmod := Nat.mod_lt (m + d - 1) hd
  rw [firstMult, Nat.mul_comm]
  set q := (m + d - 1) / d
  set r := (m + d - 1) % d
  omega

theorem firstMult_le {lo d x : ℕ} (hd : 0 < d) (hdx : d ∣ x) (hx : max lo (2 * d) ≤ x) :
    firstMult lo d ≤ x := by
  obtain ⟨y, rfl⟩ := hdx
  rw [firstMult, Nat.mul_comm d y]
  apply Nat.mul_le_mul_right
  · rw [Nat.div_le_iff_le_mul_add_pred hd]
    set m := max lo (2 * d)
    set z := d * y
    omega

/-- One sieve step on the window `[lo, lo + S)`: clear the multiples `x` of `d` with
`2 * d ≤ x`. -/
def stepW (lo S d B : ℕ) : ℕ := clear B (multMask d (tB S d) <<< (firstMult lo d - lo))

theorem testBit_stepW {lo S d B i : ℕ} (hd : 0 < d) (hi : i < S) :
    (stepW lo S d B).testBit i = true ↔
      B.testBit i = true ∧ ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [stepW, testBit_clear, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_shiftLeft,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.eq_false_iff, ne_eq,
    testBit_multMask hd]
  have hc := le_firstMult (lo := lo) hd
  have hcd := dvd_firstMult lo d
  have hS := lt_mul_two_pow_tB (S := S) hd
  rw [max_le_iff] at hc
  apply and_congr_right
  intro _
  constructor
  · rintro (hlt | hnot) ⟨h2d, hdvd⟩
    · have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      omega
    · apply hnot
      have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      refine ⟨?_, by omega⟩
      have h := Nat.dvd_sub hdvd hcd
      rwa [show lo + i - firstMult lo d = i - (firstMult lo d - lo) by omega] at h
  · intro hnot
    by_cases hlt : i < firstMult lo d - lo
    · left; omega
    · right
      rintro ⟨hdvd, _⟩
      apply hnot
      refine ⟨by omega, ?_⟩
      have h := Nat.dvd_add hdvd hcd
      rwa [show i - (firstMult lo d - lo) + firstMult lo d = lo + i by omega] at h

/-- The window `[lo, lo + S)` with the integers below `2` removed. -/
def initW (lo S : ℕ) : ℕ := (2 ^ S - 1) ^^^ (2 ^ (2 - lo) - 1)

theorem testBit_initW {lo S i : ℕ} (hi : i < S) :
    (initW lo S).testBit i = true ↔ 2 ≤ lo + i := by
  rw [initW, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- The sieve of the window `[lo, lo + S)` by the list `ds`: bit `i` stands for `lo + i`. -/
def sieveW (lo S : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun B d => stepW lo S d B) (initW lo S)

theorem testBit_foldl_stepW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    ∀ B : ℕ, (ds.foldl (fun B d => stepW lo S d B) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  induction ds with
  | nil => intro B; simp
  | cons d ds ih =>
    intro B
    rw [List.foldl_cons, ih (fun e he => hds e (List.mem_cons_of_mem d he)),
      testBit_stepW (hds d List.mem_cons_self) hi, List.forall_mem_cons, and_assoc]

theorem testBit_sieveW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    (sieveW lo S ds).testBit i = true ↔
      2 ≤ lo + i ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [sieveW, testBit_foldl_stepW hi ds hds, testBit_initW hi]

theorem sieve_cond_iff_prime {N x : ℕ} (hx : x < N) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d) :
    (2 ≤ x ∧ ∀ d ∈ ds, ¬ (2 * d ≤ x ∧ d ∣ x)) ↔ x.Prime := by
  constructor
  · rintro ⟨h2, hnone⟩
    by_contra hnp
    have hx1 : x ≠ 1 := by omega
    have hq := Nat.minFac_prime hx1
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hmem : x.minFac ∈ ds := hall _ hq (by nlinarith)
    apply hnone _ hmem
    refine ⟨?_, Nat.minFac_dvd x⟩
    obtain ⟨y, hy⟩ := Nat.minFac_dvd x
    have hy2 : 2 ≤ y := by
      by_contra hy2
      interval_cases y
      · omega
      · rw [mul_one] at hy
        exact hnp (hy ▸ hq)
    nlinarith
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h2d, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · have := hds d hd
      omega
    · have := hp.two_le
      omega

/-- The sum of the first `L` base-`2 ^ w` digits of `x`. -/
def dsum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, x => x % 2 ^ w + dsum w L (x / 2 ^ w)

theorem dsum_one_eq_count (L : ℕ) :
    ∀ x : ℕ, dsum 1 L x = Nat.count (fun i => x.testBit i = true) L := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    rw [dsum, Nat.count_succ', ih, pow_one]
    simp only [Nat.testBit_div_two]
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, add_comm]

theorem count_lt_and {len M : ℕ} (q : ℕ → Prop) [DecidablePred q] (h : len ≤ M) :
    Nat.count (fun i => i < len ∧ q i) M = Nat.count q len := by
  induction M, h using Nat.le_induction with
  | base =>
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    simp [hi]
  | succ M hM ih =>
    rw [Nat.count_succ, ih]
    simp only [show ¬ M < len by omega, false_and, if_false, add_zero]

/-- The number of set bits of `B` at positions `a, ..., a + len - 1`. -/
def segCount (B a len : ℕ) : ℕ := dsum 1 len ((B >>> a) % 2^len)

theorem segCount_eq (B a len : ℕ) :
    segCount B a len = Nat.count (fun i => B.testBit (a + i) = true) len := by
  rw [segCount, dsum_one_eq_count, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true (Finset.mem_range.mp hi), Bool.true_and]

/-! ## Certified tables of prime counts -/

theorem count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact h i (Finset.mem_range.mp hi)

/-- The prime bitmask of `[0, 1031)`, sieved by `2, ..., 32`. -/
def smallSieve : ℕ := sieveW 0 1031 (List.range' 2 31)

theorem testBit_smallSieve {i : ℕ} (hi : i < 1031) : smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 31, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 1031 → p ∈ List.range' 2 31 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 31, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < 1031) _ hall h2, zero_add]


/-- The primes below `1031`. -/
def ds : List ℕ := (List.range 1031).filter (fun p => smallSieve.testBit p)

theorem ds_eq : ds = (List.range 1031).filter (fun p => smallSieve.testBit p) := rfl

theorem mem_ds {p : ℕ} : p ∈ ds ↔ p < 1031 ∧ p.Prime := by
  rw [ds_eq, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp, hbit⟩
    exact ⟨hp, (testBit_smallSieve hp).mp hbit⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (testBit_smallSieve hp).mpr hprime⟩

/-- Sieving by `ds` is exact below `1031 ^ 2`. -/
def NMax : ℕ := 1031 * 1031

theorem testBit_sieveW_ds {lo S : ℕ} (hN : lo + S ≤ NMax) :
    ∀ i < S, (sieveW lo S ds).testBit i = true ↔ (lo + i).Prime := by
  intro i hi
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd => (mem_ds.mp hd).2.pos
  have h2 : ∀ d ∈ ds, 2 ≤ d := fun d hd => (mem_ds.mp hd).2.two_le
  have hall : ∀ p : ℕ, p.Prime → p * p < NMax → p ∈ ds := by
    intro p hp hpp
    refine mem_ds.mpr ⟨?_, hp⟩
    by_contra hbig
    unfold NMax at hpp
    nlinarith
  rw [testBit_sieveW hi _ hpos, sieve_cond_iff_prime (by omega : lo + i < NMax) _ hall h2]

end A357741Sieve

namespace OMA.SemiprimeSeven.Small
open A357741Sieve

def pop8 (n : ℕ) : ℕ := (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*n)) &&& 15

private theorem pop8_table : ∀ n : Fin 256, pop8 n = dsum 1 8 n := by decide +kernel

theorem pop8_bits (n : ℕ) :
    pop8 (n%256) = Nat.count (fun i => n.testBit i = true) 8 := by
  rw [pop8_table ⟨_,Nat.mod_lt n (by decide)⟩,dsum_one_eq_count]
  apply count_congr_lt
  intro i hi
  change (n % 2^8).testBit i = true ↔ _
  rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

def pc16 (n : ℕ) : ℕ := pop8 (n%256) + pop8 ((n>>>8)%256)

theorem pc16_bits (n : ℕ) : pc16 n = Nat.count (fun i => n.testBit i = true) 16 := by
  change _ = Nat.count _ (8+8)
  rw [Nat.count_add, pc16, pop8_bits,pop8_bits]
  simp [Nat.testBit_shiftRight]

def localCount (mask width : ℕ) : ℕ := pc16 (mask % 2^width)

theorem localCount_bits (mask width : ℕ) (hw : width ≤ 16) :
    localCount mask width = Nat.count (fun i => mask.testBit i = true) width := by
  rw [localCount,pc16_bits]
  simpa only [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] using
    (count_lt_and (fun i => mask.testBit i = true) hw)
end OMA.SemiprimeSeven.Small

/-! Parallel bit counts from the OMA A366274 finite Rosser–Schoenfeld certificate. -/
namespace OMA.SemiprimeSeven.SWAR
def gs (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + 2 ^ p * gs p k

/-- fast closed form of `gs` -/
def gsF (p k : ℕ) : ℕ := (2 ^ (p * k) - 1) / (2 ^ p - 1)

lemma gs_mul (p k : ℕ) : gs p k * (2 ^ p - 1) + 1 = 2 ^ (p * k) := by
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  induction k with
  | zero => simp [gs]
  | succ k ih =>
    simp only [gs]
    rw [Nat.mul_succ, pow_add, ← ih]
    zify [h1]
    ring

lemma gsF_eq {p : ℕ} (hp : 0 < p) (k : ℕ) : gsF p k = gs p k := by
  have h2 : 1 < 2 ^ p := Nat.one_lt_two_pow hp.ne'
  unfold gsF
  rw [← gs_mul p k, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ (by omega)

def laneSum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % 2 ^ w + laneSum w n (x / 2 ^ w)

def mskR (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (2 ^ w - 1) + 2 ^ (2 * w) * mskR w n

lemma mskR_eq {w : ℕ} (hw : 0 < w) (n : ℕ) : gsF (2 * w) n * (2 ^ w - 1) = mskR w n := by
  rw [gsF_eq (by omega)]
  induction n with
  | zero => simp [gs, mskR]
  | succ n ih => simp only [gs, mskR, ← ih]; ring

def stepS (w n x : ℕ) : ℕ :=
  (x &&& (gsF (2 * w) n * (2 ^ w - 1))) + ((x >>> w) &&& (gsF (2 * w) n * (2 ^ w - 1)))

lemma land_mskR (w n x : ℕ) :
    x &&& mskR w (n + 1) = x % 2 ^ w + 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& mskR w n) := by
  have hw1 : 2 ^ w - 1 < 2 ^ (2 * w) := by
    have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.one_le_two_pow (n := w); omega
  have hw2 : x % 2 ^ w < 2 ^ (2 * w) := by
    have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.mod_lt x (Nat.two_pow_pos w); omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, mskR, add_comm (2 ^ w - 1), Nat.testBit_two_pow_mul_add _ hw1,
    add_comm (x % 2 ^ w), Nat.testBit_two_pow_mul_add _ hw2]
  split_ifs with h
  · simp [Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

lemma laneSum_step {w : ℕ} (hw : 0 < w) (n x : ℕ) :
    laneSum (2 * w) n (stepS w n x) = laneSum w (2 * n) x := by
  unfold stepS
  rw [mskR_eq hw]
  induction n generalizing x with
  | zero => simp [laneSum]
  | succ n ih =>
    simp only [Nat.shiftRight_eq_div_pow] at ih ⊢
    rw [land_mskR, land_mskR]
    have e1 : x / 2 ^ w / 2 ^ (2 * w) = x / 2 ^ (2 * w) / 2 ^ w := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
    rw [e1]
    have hlo : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by
      have h1 := Nat.mod_lt x (Nat.two_pow_pos w)
      have h2 := Nat.mod_lt (x / 2 ^ w) (Nat.two_pow_pos w)
      have h3 : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [two_mul, pow_add]
      have h4 : 2 ≤ 2 ^ w := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
      nlinarith
    have e2 : x % 2 ^ w + 2 ^ (2 * w) * (x / 2 ^ (2 * w) &&& mskR w n) +
        (x / 2 ^ w % 2 ^ w + 2 ^ (2 * w) * (x / 2 ^ (2 * w) / 2 ^ w &&& mskR w n)) =
        (x % 2 ^ w + x / 2 ^ w % 2 ^ w) + 2 ^ (2 * w) *
          ((x / 2 ^ (2 * w) &&& mskR w n) + (x / 2 ^ (2 * w) / 2 ^ w &&& mskR w n)) := by ring
    rw [e2]
    simp only [laneSum]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hlo, zero_add]
    rw [ih (x / 2 ^ (2 * w)), show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    simp only [laneSum]
    rw [Nat.div_div_eq_div_mul, ← pow_add, ← two_mul]
    ring

def popL : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, w, x => popL k (2 * w) (stepS w (2 ^ k) x)

lemma laneSum_popL (k : ℕ) : ∀ {w : ℕ}, 0 < w → ∀ x,
    laneSum (w * 2 ^ k) 1 (popL k w x) = laneSum w (2 ^ k) x := by
  induction k with
  | zero => intro w _ x; simp [popL]
  | succ k ih =>
    intro w hw x
    simp only [popL]
    rw [show w * 2 ^ (k + 1) = (2 * w) * 2 ^ k by ring, ih (by omega), laneSum_step hw,
      pow_succ, mul_comm]

lemma laneSum_one_count (n : ℕ) : ∀ x, laneSum 1 n x = Nat.count (fun i => x.testBit i = true) n := by
  induction n with
  | zero => intro x; simp [laneSum]
  | succ n ih =>
    intro x
    rw [laneSum, ih, Nat.count_succ']
    simp only [pow_one, Nat.testBit_div_two, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    all_goals simp [h]
    all_goals omega

/-- popcount of the low `2 ^ d` bits -/
def pcnt (d y : ℕ) : ℕ := popL d 1 y % 2 ^ (2 ^ d)

lemma pcnt_eq (d y : ℕ) : pcnt d y = Nat.count (fun i => y.testBit i = true) (2 ^ d) := by
  have h := laneSum_popL d (w := 1) one_pos y
  rw [one_mul] at h
  rw [← laneSum_one_count, ← h]
  simp [laneSum, pcnt]

lemma count_mod_two_pow {k n : ℕ} (hk : k ≤ n) (y : ℕ) :
    Nat.count (fun i => (y % 2 ^ k).testBit i = true) n = Nat.count (fun i => y.testBit i = true) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.count_add]
  have h0 : Nat.count (fun j => (y % 2 ^ k).testBit (k + j) = true) m = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _; simp [Nat.testBit_mod_two_pow]
  rw [h0, add_zero]
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [Finset.mem_range] at hi
  simp [Nat.testBit_mod_two_pow, hi]


def bits (bitmap offset len : ℕ) : ℕ :=
  let word := bitmap >>> offset
  if len ≤ 16 then Small.localCount word len
  else pcnt (len.log2+1) (word % 2^len)

theorem bits_spec (bitmap offset len : ℕ) :
    bits bitmap offset len = Nat.count (fun i => bitmap.testBit (offset+i) = true) len := by
  unfold bits
  split_ifs with h
  · rw [Small.localCount_bits _ _ h]
    simp only [Nat.testBit_shiftRight]
  · rw [pcnt_eq,count_mod_two_pow (Nat.lt_log2_self (n := len)).le]
    simp only [Nat.testBit_shiftRight]

end OMA.SemiprimeSeven.SWAR

namespace OMA.SemiprimeSeven.Vector
open SWAR
lemma partial_step {w : ℕ} (hw : 0 < w) (n j x : ℕ) (hj : j ≤ n) :
    laneSum (2 * w) j (stepS w n x) = laneSum w (2 * j) x := by
  unfold stepS
  rw [mskR_eq hw]
  induction j generalizing n x with
  | zero => simp [laneSum]
  | succ j ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp only [Nat.shiftRight_eq_div_pow] at ih ⊢
    rw [land_mskR, land_mskR]
    have e1 : x / 2 ^ w / 2 ^ (2 * w) = x / 2 ^ (2 * w) / 2 ^ w := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
    rw [e1]
    have hlo : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by
      have h1 := Nat.mod_lt x (Nat.two_pow_pos w)
      have h2 := Nat.mod_lt (x / 2 ^ w) (Nat.two_pow_pos w)
      have h3 : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [two_mul, pow_add]
      have h4 : 2 ≤ 2 ^ w := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
      nlinarith
    have e2 : x % 2 ^ w + 2 ^ (2 * w) * (x / 2 ^ (2 * w) &&& mskR w n) +
        (x / 2 ^ w % 2 ^ w + 2 ^ (2 * w) * (x / 2 ^ (2 * w) / 2 ^ w &&& mskR w n)) =
        (x % 2 ^ w + x / 2 ^ w % 2 ^ w) + 2 ^ (2 * w) *
          ((x / 2 ^ (2 * w) &&& mskR w n) + (x / 2 ^ (2 * w) / 2 ^ w &&& mskR w n)) := by ring
    rw [e2]
    simp only [laneSum]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hlo, zero_add]
    rw [ih n (x / 2 ^ (2 * w)) (by omega), show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    simp only [laneSum]
    rw [Nat.div_div_eq_div_mul, ← pow_add, ← two_mul]
    ring


def compress : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | k+1, w, n, x => compress k (2*w) n (stepS w (n*2^k) x)

theorem compress_spec (k n j x : ℕ) (hj : j ≤ n) {w : ℕ} (hw : 0 < w) :
    laneSum (w*2^k) j (compress k w n x) = laneSum w (j*2^k) x := by
  induction k generalizing w x with
  | zero => simp [compress]
  | succ k ih =>
    rw [compress,show w*2^(k+1)=(2*w)*2^k by ring,ih _ (by omega),
      partial_step hw _ _ _ (Nat.mul_le_mul_right _ hj)]
    ring_nf

/-- Numerators are written in base 2^w. Every low digit of the product by the
geometric series is the sum of the corresponding prefix, provided it fits. -/
def prefixes (w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, x, a =>
    let t := a + x % 2^w
    t + 2^w * prefixes w k (x / 2^w) t

theorem prefix_product (w k x a : ℕ) :
    ∃ c : ℕ, (a+x) * gs w k = prefixes w k x a + (2^w)^k * c := by
  induction k generalizing x a with
  | zero => exact ⟨0,by simp [gs,prefixes]⟩
  | succ k ih =>
    let B := 2^w
    let z := x%B
    let q := x/B
    obtain ⟨c,hc⟩ := ih q (a+z)
    refine ⟨c+q,?_⟩
    have hx : x = z+B*q := (Nat.mod_add_div _ _).symm
    have hB : 0<B := Nat.two_pow_pos _
    have hG : gs w k * (B-1) + 1 = B^k := by
      simpa [B,pow_mul] using gs_mul w k
    have hg : 1 + B * gs w k = B^k + gs w k := by
      nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ B)]
    change (a+x)*(1+B*gs w k) = (a+z) + B*prefixes w k q (a+z) + B^(k+1)*(c+q)
    calc
      (a+x)*(1+B*gs w k) =
          (a+z) + B*((a+z+q)*gs w k) + B^(k+1)*q := by
            rw [hx,pow_succ]
            linear_combination (B*q)*hg
      _ = _ := by rw [hc,pow_succ]; ring


def digit (w j x : ℕ) : ℕ := (x / (2^w)^j) % (2^w)

theorem prefix_digit (w j k x a : ℕ) (hj : j<k) (hsmall : a+laneSum w k x < 2^w) :
    digit w j (prefixes w k x a) = a+laneSum w (j+1) x := by
  induction j generalizing k x a with
  | zero =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    simp only [laneSum] at hsmall
    have ht : a+x%2^w < 2^w := by omega
    simp [digit,prefixes,laneSum,Nat.mod_eq_of_lt ht]
  | succ j ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    simp only [laneSum] at hsmall
    let t := a+x%2^w
    have ht : t < 2^w := by dsimp [t]; omega
    have h' : t+laneSum w k (x/2^w) < 2^w := by dsimp [t]; omega
    have hh := ih k (x/2^w) t (by omega) h'
    unfold digit at hh ⊢
    change ((t+2^w * prefixes w k (x/2^w) t) / (2^w)^(j+1)) % 2^w = _
    rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt ht,zero_add,hh]
    change (a+x%2^w)+_ = a+(x%2^w+_)
    omega

theorem product_digit (w j k x : ℕ) (hw : 0<w) (hj : j<k)
    (hsmall : laneSum w k x < 2^w) :
    digit w j (x*gsF w k) = laneSum w (j+1) x := by
  rw [gsF_eq hw]
  obtain ⟨carry,he⟩ := prefix_product w k x 0
  simp only [Nat.zero_add] at he
  have hh := prefix_digit w j k x 0 hj (by simpa using hsmall)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ k by omega)
  have fact : (2^w)^k * carry = (2^w)^j * (2^w * ((2^w)^d * carry)) := by
    rw [hd,pow_add,pow_succ]
    ring
  rw [he]
  unfold digit at hh ⊢
  rw [fact,Nat.add_mul_div_left _ _ (pow_pos (Nat.two_pow_pos _) _),Nat.add_mul_mod_self_left]
  simpa using hh

def packed (m : ℕ) : ℕ := compress 5 1 8192 m * gsF 32 8192

theorem packed_count {j : ℕ} (hj : j<8192) (m : ℕ) :
    digit 32 j (packed m) = Nat.count (fun i => m.testBit i = true) ((j+1)*32) := by
  have e (t : ℕ) (ht : t ≤ 8192) := compress_spec 5 8192 t m ht (w := 1) (by decide)
  have eqn (t : ℕ) (ht : t ≤ 8192) :
      laneSum 32 t (compress 5 1 8192 m) = Nat.count (fun i => m.testBit i = true) (t*32) := by
    simpa only [show (2:ℕ)^5 = 32 by decide,one_mul,laneSum_one_count] using e t ht
  unfold packed
  rw [product_digit _ _ _ _ (by decide) hj,eqn _ (by omega)]
  rw [eqn _ le_rfl]
  exact (Nat.count_le _).trans_lt (by decide)


def pc32 (n : ℕ) : ℕ := Small.pc16 n + Small.pc16 (n>>>16)

theorem pc32_spec (n : ℕ) : pc32 n = Nat.count (fun i => n.testBit i = true) 32 := by
  change _ = Nat.count _ (16+16)
  rw [Nat.count_add,pc32,Small.pc16_bits,Small.pc16_bits]
  simp only [Nat.testBit_shiftRight]

def tabPrefix (m t n : ℕ) : ℕ :=
  let b := n/32
  (if b=0 then 0 else (t >>> (32*(b-1))) &&& 4294967295) +
    pc32 ((m >>> (32*b)) % 2^(n%32))

theorem tabPrefix_eq (m n : ℕ) (hn : n ≤ 262144) :
    tabPrefix m (packed m) n = Nat.count (fun i => m.testBit i = true) n := by
  let B := n/32
  have first :
      (if B=0 then 0 else (packed m >>> (32*(B-1))) &&& 4294967295) =
      Nat.count (fun i => m.testBit i = true) (32*B) := by
    by_cases hb : B=0
    · simp [hb]
    · simp only [if_neg hb]
      have hj : B-1<8192 := by dsimp [B]; omega
      have he := packed_count hj m
      unfold digit at he
      rw [← pow_mul] at he
      rw [show (4294967295:ℕ)=2^32-1 by decide,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
      rw [he,show (B-1+1)*32=32*B by omega]
  have last : pc32 ((m >>> (32*B)) % 2^(n%32)) =
      Nat.count (fun i => m.testBit (32*B+i)=true) (n%32) := by
    rw [pc32_spec,SWAR.count_mod_two_pow (by omega : n%32 ≤ 32)]
    simp only [Nat.testBit_shiftRight]
  change _ + _ = _
  rw [first,last, ← Nat.count_add (fun i => m.testBit i = true)]
  congr 1
  dsimp [B]
  omega

end OMA.SemiprimeSeven.Vector

namespace OMA.SemiprimeSeven.Small
open A357741Sieve
def mask := sieveW 0 262144 ds
def pi (n : ℕ) := Vector.tabPrefix mask (Vector.packed mask) (n+1)
theorem pi_correct (n : ℕ) (hn : n < 212992) : pi n=n.primeCounting := by
  rw [pi,Vector.tabPrefix_eq _ _ (by omega)]
  change _=Nat.count Nat.Prime (n+1)
  apply count_congr_lt
  intro i hi
  simpa [mask] using testBit_sieveW_ds (lo:=0) (S:=262144) (by decide) i (by omega)
end OMA.SemiprimeSeven.Small

namespace OMA.SemiprimeSeven.Medium
def X : ℕ := 44666835096
private def ancWord0 (k : ℕ) : ℕ := (if k < 2 then (if k < 1 then 0x556a5055fd9056931057292057c310585ed058fe00599d305a40b05ae6805b8da05c38f05ce5005d94405e44a05ef9205faee0606c2061283061e87062ab106375e0644110650e6065ddd066b3c0678d106866f06949506a2f706b13e06bffb06ceff06de7106edfc06fdd6070e11071e8c072f8b0740bf0752680764260776260788bc079b8e07aedc07c28007d67d07eb33080021081586082b8e0841e408589a08703608882208a0aa08b9b908d3b008ee1309090c0924af0940c6095ddc097bda099a5109b9b709da1a09fb320a1cfb0a3ff50a63d90a89010aaf3f0ad6ab0aff180b28cf0b53e50b7ff60bae260bdd640c0e330c40bd0c75570cab490ce3750d1d2a0d597a0d981e0dd9400e1ca00e631c0eac830ef8920f47d90f9b3d0ff1f8104cc110ac481110171178cc11e6d0125aaa12d4a713557613dd76146db71506a815a8a81655ee170e7717d3e118a742198a6b1a7f821b88141ca7cb1ddf8a1f34ec20aa6d2246af240ffd260d742847cd2accb92daa5e30f57134c905 else 0x2e94f02ebeb02eea002f12f02f3de02f69402f93402fbf102feba03018203044f0307110309c5030caf030f7803126a031542031826031b1c031e4703214f03245e032767032a68032d7b0330890333ac0336dc033a09033d3c0340740343a9034704034a55034dac03511e03547b0357e1035b59035ec40362500365f1036972036d230370ce037473037840037bfe037fc00383ad03879a038b77038f68039363039760039b71039f6203a37a03a79603abbc03aff403b43b03b89203bce903c15903c5c503ca1b03ce7103d2f203d77c03dc0103e0b403e56603ea3203ef2d03f42003f8d403fde40402f804080c040d5904127a041786041cde0422320427aa042d1c04328f04383d043dd604439704494f044f0f0454e9045ae80460ff046727046d470473730479a704801904869b048d270493bb049a5404a10504a7d004aea404b5ac04bcbe04c42204cb7304d2e004da3804e1b204e96804f12d04f8f20500f50508fd05112d0519510521ad052a280532ce053bae054487054d96) else (if k < 3 then 0x206900207ca020907020a4a020b87020cbc020dff020f480210880211d802131d02145d02159e0216fe021853021995021ad3021c30021d77021eed0220430221a40222fe0224550225ba02271802287f0229e5022b3a022c9d022e11022f8b0230ea0232690233db0235430236c602383e0239bb023b2b023ca4023e0f023f8302410f02429902441e0245b70247440248dc024a75024c06024d9a024f3c0250d30252640253f302559b0257490258ef025a85025c2d025de2025f880261340262f30264a302665d02681a0269da026b9c026d6b026f2d0271090272c502749b02766a027833027a16027bdb027dbc027f9702816c02835d02854d028725028910028b1a028d0e028f2402911702930302950502971002991f029b12029d10029f2a02a13e02a34302a55f02a79002a9af02abd802ae1202b03a02b26002b49602b6da02b90f02bb4002bd8d02bfde02c23802c47a02c6c302c92602cb8202cde202d04902d2bb02d52d02d79a02da1702dc8802df1802e1b702e43802e6c5 else (if k < 4 then 0x1903f0190f00191a30192610193190193cb0194740195340195e80196a701976601981f0198dd0199a0019a5f019b13019bd7019ca5019d6d019e19019ee5019fa201a06201a12e01a20d01a2d401a39101a45001a51a01a5ee01a6a301a76401a82a01a8f401a9d201aa9b01ab7501ac4e01ad2401adf401aebd01af9c01b06f01b13f01b21e01b2eb01b3ce01b4ad01b57901b64d01b72501b80801b8e901b9cd01baa201bb8e01bc7b01bd5901be3801bf1b01c00e01c0f801c1e401c2c301c3a701c48901c57101c65601c73401c82601c91101c9f801cae901cbe201ccd101cdcc01cec201cfac01d0a601d19b01d29501d38601d48001d57601d67301d76301d85f01d95a01da7b01db7a01dc7d01dd7301de7b01df8301e08e01e1a201e2b901e3bc01e4b301e5cc01e6d601e7eb01e90601ea0801eb1901ec4a01ed5301ee7401ef9d01f0a801f1bb01f2db01f40101f53101f64601f76d01f88a01f9b301face01fbfa01fd1701fe3f01ff7802009c0201d802031a020443020558 else 0x146f30147650147e001485c0148c601494e0149ca014a40014ab6014b2d014baa014c14014c9a014d1d014da2014e1a014e8a014f0d014f8d01500901508e01510f0151950152180152a101531b01539b01541c01548d01551501558d01561101569301571b01579e0158240158ad0159370159af015a34015ab8015b34015bbc015c45015cc6015d5a015ddf015e5e015ef6015f8301600b0160a90161370161c001624e0162d80163630163ec01647901650f0165ac01663a0166cf01675c0167f401688501691a0169b0016a3c016acb016b60016beb016c72016d0b016d90016e2a016ecb016f6701700301709c01712a0171c101725a0172f00173860174200174b10175460175e90176810177210177b801786601790801799f017a45017ae7017b93017c2c017cd1017d83017e24017ecf017f7901800f0180b00181550182050182aa0183550184080184a601854b0185f901869d01874c0187fc0188a601894f018a07018aad018b58018c0c018cbd018d79018e2e018ed7018f87)))
private def ancWord (k : ℕ) : ℕ := ancWord0 (k%32)
private def errWord0 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x994cb2652f23d8f9c63a29311786642ce0bb03e812bf55f66fa37aebd49e86f1b773bb25d80eba74439f9ceee7372bb90dc96e7072bb989cace3b72d3969cdceae75c3b05de4f05786bc91e94f887e5bfd609b09484d432e20f1658cfc78643b2749534bce6533679974b4e5292078d944121ad097833c095fd4fb87dcbdf5e76f0875dba15ca2e137093819b6ad966d0b699b16d686ab352dac0d546a9351da60d53698b50da9ad5d6be3609bc8ddf70fb961d04eb6781bd9df20fb87e5c0c60f30bb88344da3151bf90a49ee60736798d4a9a4bb1f48dd44fa191078806bf19f2af45778bb55d2ee917343885c16ddb6d3b685ad0d426ba3539aa0cfd67d33f99aecc96693275932cab64e32f59d4d0a682346daa6d9f6e63841c46e5374d3b31de8f227a83e7600b08788145363871ec9174a4e631367984ca5e4511c089d42be08aff77be3c39db4e7d71236a1a8acef66831fd8bcc466132fb1718b53595abdd5deae1571ab995c2b1858f2cdd636b1d5acad7d6cab805daaf3d7fcc2f633326d93cceb68434edb06dfb71fbacde28f627e5c1021811578e6497e62136794cc7a22a50da81f3eade28edb732b805af8cf064bb0e17acbb259e2b85552a7350d27f13ee9ae4d6263d2ec931491243d21c8f749724bd22690d4ac25f93a29f3510a9e9560ad059d2d9d760c20619b209a1ed826e738c1d5ceeb7b540160b10f58c8c8a256d367945c8422c50ad7ff3dc9da4e596d8b5098fec0d5cf2d41560a814fda6c926a90e46321d900e7cf3ce1decee874a38c9be8d566d23571a44d726d637c9bc8e4a76f3c91e58fca7f143422e92189734d6a8b1544b285dc30e59bcd7870fbbd9f4107c88f46ea53736794bc69e182fe679db925b3ece56252da95d2a6e4efa55d1968693f19e64e1267f30b9708aee52028192d09b048923891fc8a443322511e493c4b026a93b0a3c54a2bc1618c0264a3489bd8ec67f143323ed2f0a2a55fad6580ecef6c1b9f5ea300a855461a47336792244b5fd6f00709b45d86cb1e51ca61d0d6793385192cbb85132378ee45fa2c114d088c36215507f032c11c0280050038076020009000002e07006b834822813d0a806804622af1a70ff88c64df2b818f8dba7a845025e9434b0f5f73375b78eaf7e8c37e4513671367d else 0x81efc9f2be477cea9d1b69680d159b327650ccd8b2e658eabd5aa7d4cc91d14a2e47e85d1022145086501a00426859021f13fc88d21a3a43689d242554b49e14428252eaed6b2b45a2b7585b1e664d99bcb89772faa04435812f71edba070ee2daab2d66cc757fae05b2b3d5baa151ca153ea704ca94d15a2b46a864f69f33f07e4f6a113e07ed01a1248092d1322f4ae96d43a7d532ae565adb5cabc183317682d6db139570ee55c73ac7c50020d435831001f2bbf756e55b3b5c676cc18b2ee5a8b05622d054ca514ca834ee9752123b452854f89f33c0768ef1d93a2770f01f73f67f0f79e440280511a294a6a6141a98538a6d4e2c45aecbd9433f69ee01bfb8673ef6200c35848fb9f23a46fadc1ba31a600ba563a9e526a19312234608a513a22408881102063dc73ce61b536c704d39a43b4770e99dd3a87e4f420641e87d20a194429552825050296941aa7598b8d7eb36664d21beba1794fd603c357fcf81cf370664c1977a9f4be94529a4e4508410a1f739c658b394e2584ac8691c1ee3a4778e319032c6a0dc1e842c700c8160284598d41fa4908a1412de624d01d73be7d109a384ac9f9572b55dcc61a1b6271af31f6435806f41d5b64616b615aa814d297118a3442e7d105a033be718dd1902f8598ae9482b4590b695026e4848712224c3e8740d41ee458850f92124b09414b2e2658dd1c73c87fd0da2f48497138a8a5b8c459ab7d740fd614435812ee9c935a654c5d7caa0502945152003a266cc11602c84f49b9081c22705689713e2583f8820e41b82e0691041d84008b12c2b4628b119c39c8010a2304e8a19472ba648ca9e64569693ba9055eb3987b48706f0dfe435822f15ccb76664c5d712ab5029590e1d438a62cb713323c3d0780cc19e33c518ab14e2ac488750901101a03c03603c190230000080a80905e11c1d04107e1f4420b51cc4a0ae17c37a78105a0f490a694e2ea686db5ea4350435b) else (if k < 3 then 0xd661f2190bdddf0b69ba512992f8546610fd7abada2c25bab52a7b46a690a9f50255128043a0906874e2c540944b2bd7cc262319b4f07f40a310a894a66d319dd9ab350b363f25acd16772f6cb6592b74fa5526833a98caa5b248d44e35027bba5b2d56f3e61ef2763618cb36434d8acf6234d9ac368ba198c86d3ae05048cc52370488482211f9b536a541ac5ef1dacc55d2d557b14fe9538924122cfe72ba5ace37bbb5f2fa7b3a9b6e46db3584c85b2c53e894d2b956b35cae180b15c2f982b163ad182e46c3e2191c904b28d4da5d3ea564b8e2f41acbad7ed93b9e49a10ed6f31984c66b381acbe55aad368b48204fa8c469f8c262301fd068f5227d0a76361b0e2723d1f914a1592a97cbe59b11b2e5783f63f2799536a572be65755accbe2f057cb458aa34c9bcd6613da6d0239148e42a0f0388c8e250376b4996bb5b2f186b25cad5689e4d235109553a8d60a15b2fdccec6f38ddafc7cc3a4b379acd28d5cba6233bacd1e732b85bdd76cf46984fe42f676b29a6da6bb2d88bd5c2b52a913a9e4e05f371e0e275381d9108c40a14e6813d2095cb76632dbada74b5dcaf3744161953a7d12af56b45e70baccfe5afd87bb52a65439c44db8cf57a95469e5328d0a742b968b2602a1107c3d1b110602c211107c4215894542e1b9249c4c2f968ae43319ed16bb60329d2d7794065d59afdeb21accf5d6ab367bbcdf4f36d341469f552353076449ecf8633096494442614092391900c002a0c86442251e88c622f0c8b06e37209b1349c5eb519ed681c5a253293cd69367bf6776bac01ac9 else 0x81bf1fefc7db5db8de63af592c263b2958b05429152a04ea89449d49a51249246a591884439cccc77422790e8c43251089047271389a54ae552a353add3eaf53b0d82e2733f1f2fe7cbf9d8e672399ccdb6432994c66631158a14a220e27737184d66930978d45a2d954ba593b9d8fe7f3597cd66f391d8f29950a813e8c5427d42a24aa353ca04da754ecd6b395e8fe7b375b0cd64b3194b45b2a942a248a14e873391bcdc75341b4dc6830970c06e3d198ca793618cc6632e148b84f2e944865029160bc662c978c8773ca956aac5d33586db6d3c1ecfe7f3e1ccdd5930186c060a9164b94ea513687449e4d861311208c341208c24140002c16141207c1a160784426120d8c084432a1d5067c419e500793ea313293532f5bcde6fbc5eafe7a37daad573391c2f3753598cbc5c2f196b254add64b85a2ad209043a713ca64ca11006c2f1a8e483409f4dc724120ce86134968c876422c14ab6562b164b057ab166dd72bb9d4fe793658cc1602f96cc369b59a4d76cb318eb256a6d0a923d1ccfe662c16c6c4a2693c9c3e1f968a2441c0fc9227170a4463521920cc823ba15529e56ae58acd6f3ca21128b4420cfe7b3c5c4cf67b51aab34eac948914b1d4c653248e0723112888480f0d04c3410118b8502c170e4683d27978b2662c0e8883b27910a06a3f9d5049a53a69629e5329554c66db3de6fe803c19ab854a3916834ba3d38853e98c9e6b2f92c8a37198dc7a3d15880402f1182c02120409c3414140681c15130c84421110ac403c269048c472a198f67c4aa7944bc64b45aefe00fe9)) else (if k < 6 then (if k < 5 then 0xafa7a9aaa793917a737c6663626d6665585d545051403e43373b34353c2d1c332a282c252b302f2f443b39374554635e634d61666b6f69656e807c8e9ea8aca8aca3998b92878382867c706363585c67755550573e3948556166644c5c58545954464f4046586b62676d59656a6a737c798d9299a0a4adb6b6adb1b5a9bda7a8a79a97817f7b745e6159545c4f4d51555f594e453a3d3039353536414c454843454867525b596b6470776d68746f6d70797b73726066656e727b83887d8b9ba8a2a59497988388908c8f867b786a6e73705d616565615a7b8e8182777570888b90948a8c8b8a8886827c7f89838681817d89969e9793938c949d93949b9fa1a8a99b9694938888808d8386878075695d5c46453e403b1b1f181924232a3431312e1e2728282c23322a332f323d3e3f4863665d675f6077736f767d7d7c8da2a88b8e8f8077815d505c545442393034212b25303c4a3a1c111404060016100b0c090b16181a1f252a2f342c302032243f364744404b4b4d55616064686d7a9aa89987747560525b494d3a3b45424d48514a554f535a5255585456475858564b494e5e5c686d4d49493d4d4136373f48414849474c45575b675e6f74787e8ca5a8b7aeaaa0a89793959f9b948681788b8f7b7274726e6c6766514f56536764594f56574f52546456504a5455514f555f54434b564b4843534946625f6d798ea4a800a88 else 0x61513c433d3d4c4d4b514147443c281c1e33282c2429332f282b2029242a1d1b1c2923282624312c2f2d201226211f13263c3c3f394049545a61545c605d666b5d565248362c342827323a433e2f303f403b34302b312d3535333134322c3d4e3a383630444c545864625f5a575c5856646272686b615a5c5d6d7a7b6e6a736b71666b5f615b5a646a706355635c544a45463428283836353c3a353537282e303242414f443d3e3942383e3d2f3743403a303b30323d575556575a697e6e6d6b6257524f514b46404644402a2d313b2d2e34364046464947372d2a1f0a140e0e1518273f4c40383943372e3e3b353e414a4f4f5c515954504e4b57585c585c6b5a4c4f4a54594d4a4b321a14150e16252e2f332c1b0c1617101b17150300080506080e1411101218253126332d3337403f474e3f4c4745434c434a4e5e676e6b6b666e5951545b6a5760586060646e65585759635c5a606467615d52595c5a684b53534757545e65635f5e716a6e6b778185777770697279706c686668636e6b625f605852544e4d464e4242423434291d272a3b3546393e48554344323e40344248413726292829382b3221192a2630353331343e4a505662686767686d666b63676e627165696c6b635e625b655c5e50534842454f352f382d333b3f3a3b20222a363d3c444f372f3a46474741484d49666858666a69686c7482797571776b006b8) else (if k < 7 then 0xad6b054bb92bd29f0e1c87f061b54c999aa2a695a5466d52858a14b072b4b9c3674d174884e9e52c1322306542c4a99ac07f1a4c3750a45aa73e64591321c4850da417cdd8b776b56ae74fe0bc7ce1ab268ee4b873021448b260ca8905c4080bd92e66d5ab1752a5c1a33e755c56b25aa3364448925d4274f1baa5ea13a24050a224888d212e54d8c48ace9d3064d172c6d7b572ddc418b05fc191060cc9f56fecdbaf0e5cd7acdabf92c56a94664388f1f383e710ac4294f902c349972c54a953850b8e1020802083882056995334ca96af6cc20ba6ecd5a93ec572c690a45a9b2df3766d9e4086f9eba72fa2428ee5dbb6905dc45a9992964ed7a254b53316ca902032448962c5cc172484ca8628d8b0853a5cf9f1a9dab9625c6a566d579f364dcbb5e643609d19d3e50991208921b3c816aa4a9963d74fe1b47f05b378b0de3e76d1b376ad94b058d9cbd7b3295a834a24574c5626528562780f1320465d3a646795ad6eb152a507102556c16b35cbd4ab62b95314a992be7ace0c08519fc4ad52de5993e65abf5e6c6a366ed1af431d39f29bb768ada2d50bd0191c200072430f1a389d72b4ea0e9c4490fa34444ea04a7cfa1407d1a77f1aad7bfa725a005a7 else 0x8f2a3448d0e542930992b66c183b72c973c72f9fbe91060c27b05e4264d1bc690f22c68ee9cb266edd3c76ddd407cf183360cdbbd85166497b05fc88d0de3356c1a324aadb3072b132b6af5f3e76fe1417f264c2972e2486f01b397d0a8c9830e14a8b0e0d083167509d2e44e952e6c98ce9e3a76f5b367b0d9b5548932c3e6d3a64aa951f4664a9e3868e223a6cfa55ea163362c95a25a991a736998314ea1c2f64e9a3570fa1497ead52758b96315ec1fcaa93a5cf9d3234176f99364eb97b668a5a3664d16a756b12274ed1daf68cd93270d1cbf8f1a1b87b226c98f360c9810152a4e915285cacf961c58c1c4cbd1aa64a96ad70b96a752791294c84a9830408991e3488c2270b9f4e9d52d74f592d54b1fc998e234995261bf84c55ad60a8f9b3c917a25e8d1244a78e222c60d1d44997a24e9121a4468a224688e9b36810ae6ebdbbc6cc9a4080e5bb67afe14978fdf3a62a141e2224d0e221c58c041c08b04004912a4c5092438b9332910a4449d4a460d97a74c953a866ddcbe6ac5c357511cb4752224984fa03c9cfa0ba62edbc397020cd8ee9c3f7ce99324cc16a952916aa4868a931e4d01834587860a1091940a93b654c52aa54a943872de2c900497))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x7b164c884fa4c98111c3778e98af5cb162c5af5f3b932644d932a34286eda2b64b992d4ea572572d96b27109ebc83061bf82fe1c986f9b4074f60be88fe2bb850db2e5e9d5284aa132030483841a2438c204899724648161a1c48018447152e74f2b529532c52c9a3158c1bb370ddfc0850ddbf78e5cba89260b674d9fbb6cd5a3868d999d56d9f2e62a92a73a64a9e469572f76d1fbe70bd5ae5ebd6a966c962a62ad8b87901f4076f5b366ccda2e4c8d02548b94a43a5888f32712ab549d6354c9922654b4c99241478f2878f9b3a8cf2440913a448b962256c5a387b020408b19fba9319cb668d9ab7529d4ac4e811a65ad1abb6b023be7ef613262ea2ce9d3634082edf3c72f24c174f9cb480f5f336cd5f52a31654078fdab55ab15b96cc5b385478fa2345880f2454f913e6cb991a64f901e50e193e4c7060620911326ce1c3e992366add7af68e60468301f4081063c890dd8334cc1b2e529112948892ad66ddfbc79025459b0d8355cc11aa4c950a85ecd727409d5af58b94af5cde43e76d193c6ee5e4082ee13e76ed5b558c5f347b160b976e96b8771e1bc68dd026388149b2074d923068d2458d183b70b973954b132d4e895af64a58ad710624000407 else 0x54d99b05ad9b3574d9cba80ea0458d2e4499501b326ac94a144bd8b982fdeb95cdd82a52912245a8d3ad5eb153062b142d60c962a56bd72c54c9ab65ab56a7409d3264ab16ad58d1b366eddd366ed992748a12af64b96336addfbd8701e3770ddaaf58e57ac4ec57aa58990294c85a2c62a14a44cad52b4484a17369571f30751274870c8d121838008106091c2c9861e4cb163c6102946a4e1d32814a23c610193e58ba23c916ac6ce1fc184e1b3a6efda3168d5b3a64bd3a954c583156997b86ef5d3360f1cb980d9f3664d97a62a6d32b66c96306aa57ae4ead62454b57ac54c18a958a55a85cad8366ad98ad487cf1748812223e68c1e3690f2250b952446b58bb6ead6a956a172d52a932c58c1a3458b14ab52a51ac5cc992e5aa141f3e60c8f3c74da7529109b3ca103670f5c41890debf7b1a4437ce9dba72c18b46cfdc3258b1b2c4ca96ab46a562f66d5aac6ee5a3164e24498af1e3562b97a03c74c1b14204152c5ce9b4270d1f469d1973054c8f1e1c61636891a23c90e142450c8e323cc1542914ac52b162e5490fa23850ca1386d0a242a10a656b9a274e99624448ce1f3058b121e24c152858d9b3688f246cc14204e991a8528d52c70c5aac002c7) else (if k < 11 then 0x82e9cb25cad62c54b15263c954244ca529f3a6d099286cc192e20703000c5101a5460e1a3c70a3264d9e3474f2340990a558ad4ac5ce5cbc6ae1bb36ac1ab366bd69d2e68d95222481a3274f19407929d4278e214a7ceab5ed142b48912b058ee040911e3488d263c483327cc9709fbc891223e70bd82244a1325509d11746a162b488d5a356b5b2f5a9d7b068d19a95cd193c68e1dc375061345ecd8b874bd9b774e5bb88119ebc74f5d438f15ec786f1f3a6ce9c3d6ed1bb468c19b36eddd3064c13a250b1424549d43060c58b374e5cb96cd1eb760d14316ad9f3f8119fbc72ee0c38b1a5c684d5ebf70e5cc387166d18f2a84f91020bf891e0c79b0ddb966d9fcd891a9c8913a6499f3a5cb95329d69b0624394e9fbc7511eb978f6145891e1418f161bd8b1a5c47ee22ca972684d9336bd296fe2c484f5e396ee9bb874edc375ecd72f62ada398af5dbd8efa0bc832df438b2234388fdbbe79062c69116a57a94aa508d2a34882f1b386ecd5b35c990a87101fc08102146871a5c69321f3f62c9ac06cddc3c8eede3f60b143060ddf3464cd6ab4a78b1a54ad5ab54b91a966d5b3774f60c38d364488d3a5ce9d529c48506252ab1e2be7f1a1c580e5fbc003c7 else 0x4c955295aa93a3429509c306cc1e3868b0f266cca03664a102460e1a2830a932a50d1944915b05aad4a34e853254ab16a640997b052b162b4ca92a7426d1a752ad3a1325901b3a60b952e74c123878c9c363c7110c388050a2ca963e80c1420408131a389931034796225478e2c6d02b52955294684d213874e982c54c9b3864f9d3489522469922646d173366d1ec270d5ab054a952a58a14ae54a93a54c7532042a582e5eb182b68c93a1408ce9c446cc9320409132444a132440b132638a982a3c98e244c61018282040600183123c88a183cb9420489183254b224a8d62b60a942e60c192f4ca183464c5c2c66b15a954b16af60bd8a9489509b368d1a652b53ad64a163666d5d418f11e387af5ab068cd9b562cd92b5aad83060ad5ae54a12a54a6c88c26307062034b1a1a74d9a3a6d19a26652214a8d19d4aad6ad58a50a04ca942d50a16ac589d3ad54a942b68d593356a90a148911a654b572a58bda3a78e1dc584f5cb256d1b3166cda2e62b5a3b7ce58b36ae1bba64dddb764b553056b50a652a15ab4ea91a33868ca856993273e64e172a349161c4cc993a754213a68d182e3cd26488963376dda32587512856adcb55ec96ae5ead8b472b97ab002b7)) else (if k < 14 then (if k < 13 then 0x3c892a14274f2658a573878e61bc78edf36669d01b2660d162878e2042910203248a1222650a242954a558c96b168bd623489132848a52a03a951ad54a562a56b92ad4c992a43a7cc900c2c6163650897344088d203c711348102142890a04074d993e850a7448502448894284a84da03a7ce9c3650d9f4464895243861122346122658a131a3450b141400820409133864d921840c0e2854a96224098e2c70fa24088fa13e751a03a7ce9e407cd15124088c183448b1614200082820b1c50c20387d5224c991a53c892a84874f1f367ce1830507912e5cb1d2a4cba046a0fa03081226548d19e326cc202c54a91283c78c083c6100c2c78b1648a931c407912a78b1224487912648b9d26508901e2c4913878d264c8d1204c7d019446ca99448942a62b17b368f5db974e99ac58c19284880b2244891a14aa101e4a9d2a7569943062c1727428d4235eb0f1a38811203c80a15367511f367911e3a954243c80d982e5d0a450acf9f365899324589111c2c58c24509142c484040a3060c14289121c54e20446d12036912a046791204c6cd183058b9a3a78d1b345cf2246952993c7cc192a4490f1020306103868a102c80c0a2420c2e60c993480e19306502000207 else 0x91f8e7a65a28aedbecb2fb269e481e71a75f69675f7546dc92179c72395a6176db71f921a699657e27df79e9208aaaa47a89a59e16d86134513d04d341448e34641971661c39365669e8a5924960a22a6285c6955d444e4986dd75d7df9e9a248e6a679639209e88e38259b19a26d869759245575c7248a69a27e08238ab92ab66c32d2fb32babaa8aedba5b2baaa9648dd761768b2999b9db69c6174144975935d25102ce30d38a48f4152cc28e5543c729020f55475b6a2863ae586171da6495c69975c8dd7a271759144d3904d265d49351559221134f5913957194168a892781faedbedb6ab29a698629a885886469f75d61a5965998543914ce51124834e5dc72175d8e265b5935576596a279b5d159249661b59654e5135d359661a7e4821925be99a99e8b6baafd2bbe6a67a61beac2ebeb9f0ba8a2eb6cc30aaba26b698e7868ae192b92281e85e7a89e18e496a8a371a6d84cd49138614b4d448938024530d3966d661a5dd34f44d3010071cf3072c43933d26a05e39ec95e865a2400246) else (if k < 15 then 0xa2ab2ccb8d32db2d77d79cf4db4cf1bb3dbcdb6e7de7bffdefaf33c698e7a68b269ecbeeb2bcaa9df7e79e48a7aed9a3baa8a8ae7aabbaca6abaea68b65a29a6ba6dbb3b2edb8d2cb289646e196279e8e3a679629609a9ab1aa58e191f81c7a38a06584d74d86dc925aeab2baa8926ab2e7cf7ce6fd7dcb5cb3c73e74bacaf19ada6fbf2befaef9eaa658e48eaa6aba3aafa26a28ae7aecb2791a761760921a249a6aa48a39a4a289268a691d65986099d9679a58d955679d6586607da9ebae38e295e760964b28969ba7bb4c6db74baaa68a268dc8639659a38a28a279755a96491f8e27e59207e39226d96da75f9a39a185f8e9a689a79aba6392ab2fbeaaa58df8996de8a275e8e25cf3944d239049730c14e2441c000214628f7598209e37e895f6db49051228a24944c3ca30a3d22841831c82863c831344f18b21151665e7a6bb0b30aa5aa99e16d26a49258e39ecbadaadb686dc7dc7e09a48a39a186486c9658e48a26575d481d8629e69eb8677608e18648a179e6176567d959e82300236 else 0x7669e6aab9ecab2bb5d35cb5cebbe99a4755762922a6679e76771d4d776186175d71e7996d95944556997d95566d881f81d5924185d979d9608609a08de6df69b79975e6964533d55d55d369861c61549238b3cd3491051c82cd24f51261671f7627db7dc61155945148b39138c34a30f4555d448920a4cd30f3ce3533d34894d64903d75da61c81b6585dc5db6a075f6da5907187986d755a89945861a5892862903cf3cf51138f4d255254d3cf44c34f48b4997a2928863a3299e86985f7df9e8b30aefc6cae59e79acb70aaeae8a6dbedaa79e471c75d8239a389f9a166071a7dc69e8618e489c7da69f6d87db71f85c8e69a18df85f6594593d234c34f38b24824a2d034520728c10b1c400510800824614934d20830a49169965d9a79df81d65949141555859d7d961671255a69c69748c4985534914935135585923d344f3cf24644e59249444b49c6985d66df7a286ab6ca6ed70badaa6a6585e79e825825a62b2cb6baa7b669eba6ec36df6dbcd72d37bb1d35cf6becc709eb9e175f001f6)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x4525dc6586d661d6166db65130a3145512525942093894505194a07dc7dd75a8659e689c55b59369d7da81c5d55984d45d959348f5503c924114524f24b24924f3915925965115d030f55d6d98197a27e08df71750d34b39775e69a55a7194d46da69e81e85b61761659461665765638e3c93481461c330b29128c2cb3cd40f49365b8a079e7e29607dc6d549455761475c59251645461a69779f6176df89b72065040a1892cc30a2c800018b1c518b3de71b96ba2b9669248e081f6187156145166d875c61a75c86185661f5d140f40c34e3d45914902884d048d4d669a6e171d71779f85e75b6174ce35440e3883d449269648f3d24504503d045361671f79c59b86079d8247e1923964aacd34aeea2591c75d7e08a6a2671b5d655751135454f44e1c010824725140f3cf3933d02cc4112cf34c34d1ce44f30b25030e2c738e38f40c2cd0ca3875154da69a4d03942d33d04533d440f4504d86d23060441cb3cf54e3d369855971c6985113ca3d038624a24b3d269b5d879941454d31149400146 else 0x86086081fa239647a671d79c8e16da75b75da26b2ec70c73cf7d32c2db2dbb3a27927b299ebb2a8e69248229248de8238a5928b2ccafcedb2ea25a2489f96389a7186de7de6de85d69e7de79f8627a27df79e71451859881e75f85f9228a592385f96181d71d7176d65114d151b61d69b6585d755861d7a28a589e65655b65655679a867a6dcaec31beda669258de8639a3ab3d2dcb4c73bedd34dbedb4bb5ba49e485d89c8e28a18e48a49a6a27a269e39a69a9aeca6599f92781e75d6dc7e399f9a8964b2882aae79659616dc85c69765c69c5d861b59951b7218e98a09ab969aa8a648a47d859a718828a669a9a2361c721729aa89ea92061c7609249637de75f7e27618618e28e391f8eb92ca648618616db69c863aadb26aefaaab71ae38628e575961034f34d3881cc34c29120831140b2481801c541044c2cf41044b38e2cc5165104d228f4d951a65f81f8e37dd7699a8c6ecefb2a86181c69965b5d885d9a7aecbf0aa19a8aaca6baa8aecb6ca267da86392582289e76289e61c8a300236) else (if k < 19 then 0x6575d86135945155586195946575d86576e181869a4934564cd40f41469c5d469965c7a485d5d459445455559e79759979e7d965349041544f35145228b1482872440093ce3c92081c82051831451cc14b34f4932d135775e89c6d84d14d975965a65a5d24954d56db8237165935535577218a18e586485e75448c3d040d2104d565d79c6609217206d96dd8e485f7595985d57a69618de929967aaa9289248a685e86481869c79c82179b75f7a07596df96499c7df8617e16da79c71e71771966082585c71d61451b65269d6da5d35585587a3aedbeea2692289d7e069665c8e07de8e7aa3a28a2baa68e2a279a26d98a48a07278a389d6195954d361c51654e3cf41138e2905155124145d739239020728818d2cf38c2cb51a71c65855a6d96da69869c71b6168207df79d75e75f85885e7a282296485e7206185d359140f3d040e45859859a65a69f8637a481c71979c7da61b79555c79c76075c69865d79f79f65b65d71b6d66dd6dc79c7a18985996996176de71b7de71f69f6175d95d900196 else 0x8689269e37db75f79d65c71b69b6d451854e4935944d659460f3903513493124d761a5975145944da6987dc71d75e71c6d74913ce3d140c29155761865a79c81c5d75db59665771d69e7a081d8608648e1825aeb99f7a179e69a6556995d96dc7618ea8a49e1868baebf0b2db6db6aa269e28618e4a289a69a26936d359455b65e5d349051361659955969a61975f71c69d6544134cf38b2c428b1c004318614404718a2c618a3d138e34f55951645149120a2d04925177207e285e81c7627dc6a1825a259639269608e58a58629acc32c71df3c72c6febac74d2fcaa9ec9a89268258227de79f85c75c81f5d54d35dc79c65451855d7a17db71f7dc82895e7e38a58a5a6ab67a67a6caa89e08e29258e582485f71b65565c7dd7dd85e85e79c79d764928ae99259208218a68a38e6a268a081d75d7dd69861965c7954d159c6e27db81f8de8e48a47e272171a6dc65c69249461545149571d7155553091082c200008208728c30b3913cc49134b2041c40c30c420a5504124965597de85f79c001c6)) else (if k < 22 then (if k < 21 then 0x6df75a61c55b71b6de6d955559c79859138f40f5535505d84cf2d241149545151651271c6eb9e481f7e19a081a7187986996d85155145d13cc24e38824720708324e3904d65d15988237e482169969a5d059555461d71b61450f41045879e7d87164d561559355c6dd79a69865b6db7a081e867825a619648db9237e06996565555104d879c71c5d75598a289d5d56986e086086791c6218a28e58e8a6fc69beca31befbac9a18dd79e8618a58618e18e27dd81e75d75b6d96586955d551671848f2ca35038c3cc31045651251355345365661b7df79b7df8e6b2baabae9923a248e8aec9a599e81f61a65455981b5985d959851648e38c3566195d85925524574d32880c318d18524614a3504533d444c30a3880c018b34f4d65575934d56d86976d959138c40e49551661341051144f3502ca28524540f4545165554d03d35d359151444e41249555455340f5525185535996e181b69d75e9e69218e6966926a28926a64b2ca29ab0d32ceebb2d32bb1bb0babaaa969aaaa6285e79e65759800186 else 0x69b61a5995985cf4103cd30d40f3ce30b34d40d38e44c2d02891c618320828818718c4d440b2d03914135d65585d76186965d655238c30e4555556195566185d44d44d240d34934c34c24a38c24810414518a20500308320f38e4134935186d865b6dd8e39639217df9689eaa299a8a279e6ae98df6d965855245361259345965965b79b82182189f8e39e282171c7d865771a6dc82179e85b7d97a286281e7638e37e075a65a72075351765c71d6db8238de81d6de6566164cd4925134123d84d138c1860c61021481c624d34e59351249239349240e3cc3cd51671e6597176934d548e20918d4da85d75959769961859779d7a38df9609a19a8a679a48629a6a24a6bb2ec2ebada69a2dbe88df6da6a08a07228e9aeeae49a3a248e381c61859a65861555a61c6565975967185de8239219668a27dd7de9a19679e38e38a5a69b2aa6786076182385f7a09617e381875f861923860869b25a279638e3a29a219678e39e79638da761823aa78e77e081b85f81e69961661f7df89f8e38df7d800186) else (if k < 23 then 0x41040d24a28e34c3ce39249659951549051671f79a6986da81f7de8647e185a5d561961555449251671861851459451244e3cc38e30b2d134b3ce4083534d12d02ca28d41155869861654f34c49451338f30508514110414320d34b20b30b3d24d440f45240c2c83914d334d2cb2c814218314728528610520935040b2cc3505114d239230b48f5954d65964d94904124503915555584902cd28914724938d3d665659455971a6945136185d84526174d46195d95166133d54544d961961455251148e41034e28c4d438e4116145575db82075f75969f7dc71a71c7a19248628e17a085e7db6dd86169749345559851235044e4565566d971d7607dc61a6543d248a2892c31ce41138a30b2d338f44e38c1c42050092482c71062091c928c4123cf2cb28b1c92d04514d55dc75c96a9a896379d69955551559340d41440d34b28d2cf44a28c4503cd2c92cf4124114922c818934c40f4944d85db71851655555e79c69769871c75d6dc75a76075d75f79e6144114d569965a6573ca2c730c39200126 else 0x38c30d3912031c610924c30b2ca28a3cb2ce2cf30d28a2052c604200100210614510728a14a20704208510a2cd41155359358f4925965154555135d459151455475a76279e8a479d6974935144906154d86608228a075c6d64d04523cf3d14135995595d551465555661759755238f48f4124d13912d03d03c924d28a2ca48e3933513d14d269969871b7965924d55d35577195df7e096379e61b5974d149655551459449561655865b6596955513d149761959544e3d345351b4d351449545348e38c3d561869961871e71d75e6e17da6dd69a6db6935114954976db6564cd34c30a30e20f45371b71c6db7e189f5534945945164d04d548e55151a69979c7e18e78df81f8e396281e6d865951651455665b71969c79b6d96d75d75933d255348f4cf4902c718618938c2ce1c32082473544ce3525545175d45986df82385f81f6db8216d75935596186525135d95535d451351034d59751251559761b71d71865655038b44e28b38f2ca38e2c81c418f38b30c41444f3cd4102d045455555300136))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x9e9a258e276075e72171f81e71e7e18e4a29a67a2a9a88e075f71a75865959d75761765d65761879f8218e38aebe8a6aaa58eaa70cb0d2fc2dc6ebaec35d72d70c2fcb6cf6cf2cf7db2c72df7e31cefcb2c2bba9b2dae9a27924a68bb0bb3caaa24a6dc6ec37c74df5e35cb4c33c71d32d36e3adb5d30d76cf1c30bebaaebf0b2daa79e696d9a58e48e49a4ae5967aeab28aaab6bcf7db8d79f3ff3af3cdb4eb8d35d31c70c30c2fbaedb1d73d77d39d32db7e7ae38d30b29bb4c6faecb6eb6aaeea6a9628217e381b6154d140f4cf4104504d43cd2831820c500734b30e55971a6996db6e381f81f823a269e59a89aa9e59a292189d7195da71d6de71861a65f8e38e7a6ba269e68a06de8627de61e81c61c7dd59761e82079f7de7a1963aaab299648e49629e39a58e386585a5d45986195d665b65c65b75e65f8208a38a06d85145995945975d869e65d8e1924a6abaa9e182485e75e8df71865b6df96389f822966a2bb2dbaebb0baebb3cf2b2b9e59a79659669e9b67a29a25863969aea002a6 else 0x5556d65d859459755a4cf39044d35038f30e34f44c40f3081470800071860c71862cc3d04115d96584d34d341655655461645358f4124935da6587185903d05d34934d148f4d349135548f34d30a2cb30c34c1cb3092893103cf30e51451451445455f79c75b6de7584d34d23cc20928924f4d549450e4124d555345155861755761a6995944d024920838e30f34d3d451951651355861869851540e40f4d34505564954904924515d45945525994954d355341339359a61561975c6176186145955564955d75dc69a6dd51859969f69c8a48659279269ecaabaa8ae69e59a27dc71d79e6d96185d56166175965134d45d85d65d965a69955451149248f3d649145348d45041130a2082c82c214628d1c91c82882c828a30b1c31873513d151455450e40e34f3ce2cd30b24a24938f4544914d24924d14954d134e3ce3d040c34a34a2ca30d2c40c82c824824b3124d451855669b8207e375950f30b50f49040f2421071ca34e44d2ca2892051040c81891862491462891c728d3cd48d2cc45400146) else (if k < 27 then 0x926963a289a68e279f79c61451134928d40e38828d34834b3d138f3114125526135d75d76d96df75b79b75b5135a1861a24a2baa5965b67aa89a9aa8923927a669a59238a28a4a68a69ae78e38a08e171c7196db75f75e81c7dd6d861c71b7e18639279a7badaedbacb2cb71cf3cf5d34d78db4dbadf5cb1b2ec72cb8f3eebaf39cf3c2fc36d31cf4b6dba78e07a18617e19e4aedb6eb699e5a6ba2aaa9af0ba8a699658e8a6ab6cae8aaab6ca68aeab2ea689219607df7a072279f85d7e18a18a085f8e495f8e4966a2fcf1beab289aab2aaeeb2bae89e59a8a66aabaeb9e592681f8a185e7dd79e8659627629638a18a59a9a28a30c2ea669659a39a7a2ca6aa2aaa6a67926a699a68a38a179b82179e8a59e69a185f92589e6dd7e5a279216de75c71c79b79b6d96dd65d5965d555961a5114975165d85114945db6197195d975f82792079a69b65b7a081f86286181a6155134935575514124cf3890c008504128c20c2072ce4944d56dc7df75c81c7985d444e4d24d351555355761c82100216 else 0x4ce38d34b2ca2461851c920b31138c2482cd39044f44e3d349038f4103504124975902cc48f3d85124534d25565924514935d655451248d38b2c930e3ce44c30b14728c3103cd30a2c938c3081c828720b24418820a24b2ce3104905935954915566156d76165d56da6db76175c71f8e389b79969a6996986975d134e24b20d38c3514515104965534935984145135114d44135164d03cf4535db79b6996975546175904124d149149138f51251865b65871955759769961140d40f41045045149148b24f34c38c31234f61459565981f6da71a6966585da6da61659561549341049559755351128d38d38b30e4535d14114d559439138931038b24824e3d138e3103d03155176165144d96d859438e3115124d24913d04104d24944535155515955933cc40d28820610718730b48b28b2cb2431001421861061052082441ca3914114cf38f39034b34b24528a24a31140e3082ca2051471c928b2092021840c41061882ce2cf41038e38928d28824c30b3872082c71072d04d058f2ce35141100116)) else (if k < 30 then (if k < 29 then 0x2cf48d4924d34d23d150f44e3cf3114934d54cf34d55761965a6de81d71a66089e81a6d96544134d03525114503cc30d2913d33d25186dc6d96155575974903cd30d39045145039038c24a28b34c24b24b28a2ce3904524104d45d551449340d38e3d45156575934945575555d64925945945d64935d759861765a59961b6574d254d30c40e5534d034e45045449328d38d28c3d038f3081c70c200118308428b2cf2cd34e34e3cc1ca30720b2462071052472882492cb2c92c930b24930920d30a1cd34d3cf5514553d03cb38f44c3492091c61882c82472ca2020831061420c82460c310514300220c28c38c38f34d4584d145434e34f41149759a5974d23935124d54d44d85d85d669755035238e3902ca24a2ce30e41145651545140f28d40f4cd30628924714724720920d28d38e4944935585966da71b7a07a071e79b6da5d54d459349038d1871c62492482cd3cc34e30930f3cc3cc3092880c62081c93cf40e41038e3d451251a6d971b79d6d85925974d95d561755461961440f38d000d6 else 0x85b5d44d049255a65965a7df7dc69675e7de7db75f81e8618e38248e485c61969b79d8617e492389e81d79e7a17a285e75d8618a181d82281e79d79f75f7df92796a96ba689eaae99eabadaabb6fc6fae79ea9e382292189f7a17dc6996d96de8219249619649a58e081d8638a375e7e38dc81d6585955145d85955d859965c81f89d9289649649658e48e58a592185e9a6923969aacaea967a679668a08237e17dc6534d038e3d34d649051665a61869655759f71e69861761961861a71d79e61659b6165934914d53913cf4125585d25135534144955165d66565de75961965f7197207de71c7df85d7e185f79c65e69b71a61455234934c1421050800031061c720920a1881831ca2492891c81ce38e5575155da79d65b79a6d96165976de82085f7e79648a48a18227618a791e7da69879b7196d87208a4a248e38e496171a6d96995d54904165d669865861a65e8e585e71c8238a59649248628659a389f8a5921821966929a6696ab6cb2daa79e37dd7609679e59259648a289f81e85e001e6) else (if k < 31 then 0x28928a34f34e38c34a2c91852092c82cc34918618720824930d30f3d041134f44c34f34a2882072c820c3082082cd38e34f34d30b28938c28c30a24a1ca28b3d140e45138c34d40d30f39141444d38d34930e3c914714400208200304100018e30c2891cc34c28b18a24b2892c81892cf48e30e28b3cc30b30a18b28a2861861c924d2ca28c28b24a30e24b34a18828e2cd24a2c930a2904514513d65d95dd76086696175d75a69961c65849551241130d4535165196db6d96955114123d034e44f30c2cf40e24728824a1cb3113d54d349230b3d04954d25da69b6a071c75c71c6db61d7de6d75976175d65985954ce4d248e30928e40d3cc28a38a40d34e3d238d30f2ce38f3d049161b6574924d04103d248e38c30a2881c71c61850ca2ce30c30a2cb2461ca1c610100204110310518320a34c34c34b2cb2c620b1871420442071440c61052cd30e40c30d24a30e20a2492cd28b34b2c930c2d039040f3d255351449249551255338c30930d30a34b28c20b2cc34e38f30728f3ce3913ce000e6 else 0x6d765c71d71d79b6db5d95975955954d45d541349355555345669865641549155455859359761859b81a65c71961671971f8238a47df8a28629aaa68925a279aaaacb2aaaaa259a6a258e479b65c7e08616db6995d74d65d65da69a5d569b79969c6dd69c71d6db5d95d75d240f34e38d34b2cb2482860c31400c10010880c41871881cb30a2cc2ce4124924d03d25d965751345251655549030b3d03d040f40e3913d03cf28b2cc30d24b2cd2cc40e34b24a4114126586d969b6175d665761975c76079b6da61969c8609aa99f79b6df7a17de7df8648a38a481d7e27df8607de8607de75e8659259259627de71b61971e79d6dc7df7a07a179f8619248e29a8aacb6ca699e7a28b6db6cb6daaaa669689e69239248a18a57dd6dd69a5d765955b7e09228eab2ebaab6cae9a28a269259a38a38e6a679a69219679638a075a61c5965d45976da65b6985915566176d95da65c51875e75b6dd71b8218df71f79a69b61a5d759649255869c69c65861871d6d96d965a5da6585955d44966955d900196)))))
private def errWord1 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x34d3d455661861e82185f81f8a28208a285f82185e79e75e85b6585165955d96196dd71d5d455655655661655134f38c2ce35249665555465961340f3ce45241340d24b34d3d030b34b28720b30d38b20d49039145049041249141551349038c3081460c61451091ca2cd3903cf40d34c2471821850c50c00431841492081c928c3081cc2cb34a34d3933cf38e35238c3092461451051472072491461441041c92c928c40e34e40f4503934d64d34d65514d65d859565a6595da6545975503cc30e44f41244d28c3904524d245555551440e38c30a18528a3ce44f3cc2ca20934d4904cd3cd30c2881c51c834c28a30c34b29034c30c4123923104114145545544924913ce34e2871c320e38e4924925105565134133cf5135135d455249034c41035038b28c2cd24c34e49340d28b34e4524103cd4534575d45955554d245040f3514cf3d034e3ce30d3cc30c3cf3cc30f4595565995d55934935d769869861a6956165165d65974d55995d55d96565533d148f4d04555524d144d38f38e38c000c6 else 0x20918618628a3c934c2c938c39038c38b3114145154513cc40f2ca20628a1c71441450c32091c62ca44f4502ce30a30a2052881882462092870c71c72882081810820c50021072460c510520a2892ca20a28a2ca2cc35041140c24b1870c62ca2cc2cb1851c62052c828c2882cf2c828930824a3102c718714934c2cc2cb30c34e35048e30c40f3ce38e28e4523c920a2ca24a2c61c928c30a2cc34b2cc34c4525514914d365965761c6996574944924115503d14525534d134e38d34d30b28a1c80c50c40810421030c824a28c2091c80c61032072081c818720824930d35030a2c820b2492ca30f34b1862492092ca2052072cf49044f3ce35044e38d38b3d04934d45d85d551248e4925955d759338d3d055459245244e3903d134d3ce34a3cf3cf4534124125124954d65956155165d64556596d95595d765e85f7175d555130e41130a2891c720b2861882cd24a2c82c72881ca1c62030c50840830820411851891ca20838e51451661965a71b75e5d55955db69a7195d75d23cf38a24a000a6) else (if k < 3 then 0x5945124535595925d44d24d34d35535114d13892ca20d39040e30c2c81841450c41400c314414618934c28d3cc38f4d65de79961a69861c79a75c7de6dc69b6986566da5514114925545d35d665c79e71b7dc75c5da75c71d81f7e075e75c6566db6da75d86289f6da6d75554d045559a6575923cd38a3d141549749044e2cc2cd3cc39238c31041551359869a6165566175555d74d041561959759655659755669e6d769971c65a6154d55985d65955534935524d75d655759955a6dd6dc69665955759651345034f48e38f4524d14504125545565965565995d869b7176555995d96186145135114d15124945155565934d44d45524113d14cf3cf3935534d75965dc75969c71c7dc6d865b65a6566176995d54535985134935134923514565996dc69c81f85e7a06995d75d95965964524105556586596576d965b75c75f82075c69b6995d45935964d45d551455665761765851b79c69755555444f4d45155d85565dc71e75c79d9228617e081d75d81d6975db69a61b6185da6575d451600166 else 0x65655761b75a71c8218e07e182181d7de6dc65a71a6d96595134914534d041038e30b20624930f34c28e38d3cf4945d559b6145134955d64d55555165966d95565586985586155d455445149245140e3ca34e34e2cf38f3d24d248f4134924955975985976586197186586596176dc65c7186d965765965a61555340e38f3ce4925555d861765761761a6da69d65659551761b69e7a17dc6db59759759a7595575d761659045151359769a5575976176de75c6144514915535125154d25114956186176154d45d861a75c6586596585d75134534d14513cf3cf49240e3d33d35565134504925586156176585175d86954965965575d955655551655655555565b5d85d661765a65a65a5d965a75a65769954f5535133cd4d451669c7e085c6556175954d54cf30b30e34a2492cb34f3523cf44f3d03cb40c2892c834c38b2882092092c920414724a30d30f4d24d34d54934d45555d85114934124503cb28930b38a1c81400400441cb24928a28a28d3d234938d34e34d3cb34e24920b38f45500156)) else (if k < 6 then (if k < 5 then 0x8ce709ce7394ad38ca118bdf38ca306b5ef7320c5b58a6422e8c5cf73e159be3284273ada9194a10856939d2949def9c6b17ce75def318cdf18ada7393e519cad5be358c5694adeb4b56959ce5194e307c654a4a119ca307c22f7b16c410a5218ea4250729424104e93b14b62969424ec4add18464f74210941ce94e128bdaf84234b4a12946338ce50941f28be34b527494a517c256b5694a3dd0746307ca107c2306a0a6425473a4e7531f1839eb739ee7316f73dd08d25284653b5f16cdf3ad671bd62d49c23074a7384e54946739c60a73129394c84a0c820404314c941107520eb5adcd635d06420e5ad8d5c2107c60f9ce958c5f05a54a5a10652d4a5b9ad5990a642918be1083ded8ce7283dce5a968631ad635d08ce7084ad5a52b494231941f19ce917b58b84a53a4e539ca98b5b38adeb4b56518420d6b1af6c1d000105 else 0x30e34d2cc30924b41151559d8218607e079c71c6594d25576596db6db65a5965185d64d13cf34d2ca1c614418820b2cb30a2cb34b38d30c30d3cf3d039340e34a2cb34b28a1c91ca28920a2462071862093081821031041430420c40822061cb3081461c71481ca2892051010831421091c51842492040811041c81851c614628b3ce3cc2d03514cf40e3cd30d30c2cb34d34f30b30d30d2081851c72093471c71841000430c20800461461481c92861c92471861ca1c72ca34e41038c38c34b2cb20728e30b2081c930a28a3ca34d39030b34c24a2c82ca24d40f49045451449148e3ce3ce1c938f3cf41145049448b30c2cd3d35134125545585d65165d761a6144d24d245455349859765761775d79c71f79b6975595d34123903cb30c38b28b2c830d1891851060810021441c51471c51850830811430c21030831030c41061c62093092461451c824a20828c34b30e34a2cb2c91c620614828b41151441244e30f3d03ce2472492451c81c618724728b2482cf30e4545523cc2cc30c2cb000b6) else (if k < 7 then 0x6ad47398a651d6b5b16b41ce72a14739d652212b5b56e8b5f07b9d29e2d48d2b39ce75a4a93a462d6b5ac639cb4a98e7421184a5184675ad6b4b6338bd677bd6728d2927c63195695931b18314d7b14d6b12852d2752db29d67193dae739cb4a98c6ba0e7396a51cc841ce74296a5a9d2ad6918c611731ed7354d7b52839cc629529415085a1f08ca10631f4ada727ca159db1594e11935cb83a1094e1173ded73df17ca6c6b5ef5b16b3a5052908639d6b5296f72dcc745ad6b9cc6be3183d8d7c6928be117b9cd641d0a4a32945f095ab6ad26f84a54ae2b58ca528467072d4e539665a9ce731ce7b252a51ce741cd5a9ac5b1aa531ac73dae74274aca2e846329462e5b1ef7b9c832d273186218c61100865ad4f6356d7ad2a514e749ce84ad495a52a4358e6ad6d7398e6310a525072146231d2b5ad91a52916bdf27ba0d000d5 else 0x8ca34a4ed59d2907ad6d7b5f2a4a707ca1293dce8c1cf7422d73e738bdf2a5ad49358c635ae5b18d846509d273835ad83dcf8c62e845f294e2e8ca6e94650939ab6a52a6ad2a6b16b6b1ae6ba0e6a96d74a528d2529ca528b18ea56d5ce6d5a5ef9ce6dadeb5bd67179c6327ba127c2108d2b28b5ae8b9cd7b569631cd6b18e5b9cc5b5ac5a4c9529eb6318b498c62946010c8849d0b5b18b6adaf7b56d6a58d63dcc6b9f07c20f73df2ada77c62b17ca729420f7b98d7bdd06bdae8463184231841f07c64f6b56d62928314a5410a5120e732dac83a0d7b5f07c2107bdd37b1cd73def7b56b4a96a4210b5b18d6bd8d5b18c4a5084298f741cd8bdeb4ad4b4ad884214a635b185e939deb8c5ab59c1ee83a0e73d8b735ed631695ad274314c6316c7bdcd5ad08418a218c0220c63218e749884294c749cc86a98b6318b4a56d000d5))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x7ba117bdee6b58c742107b58a5b9ce7c2927c1ae620e4214a5319284316a5314a5b58c631ed72d8d8c5ed6b9af5a5d08b63173e106ad4642d6c5254628ce6418472108739462088c53a94a5ad8e7c18d735ce5ad09431484b1894ad4b52def6210939ce520c84114e74a10941cc6399094b18a5258e6adad5a4e75a96d6b65293d8e7bdcf6b1f1ad2127358a5b58d8398c5b5ad7314963611941ce939cd631ad52d66321085212641cc85a5ae74e5085253a4e118c6339ce507b5ef839ca6b58c59c833254b639ad7c1ac5b18b42d0c4a0c019887494632146529063314c941cc93294a5296b415076bdee73dcf7b18d7b18b636126b1ab6a4a1094e95294c6b16c5ad8c73e0e7c275a4a1283def8358a63108424ea5318d5ad8c424e6214c841cc64a12b5a929420c5329495212a5a52b5a9497292b5b16b6b6928ce72a4dcd000d5 else 0x841ef8b9ac6360e82d4a5316b635af8c693b56f9e6ad8ce2d5a52b393def9dad6ad2d29d1ad6ba30739ae6a94a5314a5a0c9498a7425cb51d4c5b18f8c1ef7c2128ce93a525384e928c654b5a9594e7083dae6b9f18c1ae631696356b746107396a531ae6a96a6b5cf7c2319c1ec7d297ad2b4b5ab2952509d316ad29595691852759524e731264190a4b9cb6256a421263ad6a3ad695adad845ab6c631846307be319465073e31841ef7c5f082d694a948428c418021190c432dae846129d2b4a529494e938cdf0a4675b52b39ca518ba307b9cf7b5d094a519d1f08c18b6294b5a92a4a0e839cc74990a6b9f07ca70835ac5a8e53a12831ce9635cd839cf8ce739dab5c5ab7c56b4a463194e916c1ac83e5284a719da30956d7b62b5a5a928c613ad25183dce639ee6b9d173db074e93a5653b5a74b6356bdef5a56f28c67000105) else (if k < 11 then 0x6a94a4b1cf6b18e83df09d2b59ce95b4a3395295c5f179d2b58ca728c6308b5d08316c4b1cd8bd8e8b98c6b18c5b63194a319420f7be0e7463494a519c6318460f7bdee6b1ab6359184a716bdae7b56e7b96a4216a63169631ac6b9ab6bdf18ca318396a62548298c53a1285250a394a529464188c96c1ee62d8a4296c6316c5a52a5a548410ec6c1ee6b58b4292a63dcc73df1731694292f7a98c739ab5adee6ca959c5d194a11739f29cab49bdf09c20d7358b62dab42908520e939ca63a92a4298951d294a1ae5b1ae6b96c6316929482080222a0e95a5063a0e849cc74a0c85a94c5296c635ad5a96c5b1b393dce7b4e86b1aa5216b42126394e621ce43a16d635cf6b210941f0846308461294eb5a46528c63073a0e6b18c5363083e0d52d494216d6bdcc520a65a5084a12b62d494210a5292b620e7298a7529ed735ae000e5 else 0x74231a46349ce528ca73846307b92b63d8a5292949d6962d6d7be0f8c2328422d84ad493dcb6318d6b5ab5be107c5eb639eb62d0a42127418a319083190a510cc52908539d295254c5ad296b1908bdcd941ee84a308c22f6c20e7b1d39427594e529d694a4a107b9ac8422f84e719d694a52b17b6117b5ed6298942d6a52d6b4b1ad7bded6b5ae835ab535cd629cb739ae6420d83dcb6b1ac6ad2c6aa10735ad531ad639ef8c653ad294a56718ce929ce2f8be2f8d2928bdcf7d1f094e0c839cb62dcf8bdd173ded7bdb06b52a6318d6298c6b6139d2749c5ce842b7bded5a5a94bd6f7a46b6b62f4b5ed9c5eb48b9ed7b56d5a98d635cc53169421094186631cc8294c621084290622106010467390e630c634b98d7c18d7b9ef62dee73e0f7b1ad6b18e6b5ab7bd6b52d2942d6b4988428cc73a0c73a148414c95254a5b1ad000d5)) else (if k < 14 then (if k < 13 then 0x635ee8bdf172cec63a0e7bdab5b14a6218e6bdce6b9ee5b948421283906428c2100c41110044210a631ae6350b631ad7bdce7b96939485198ca5296b5a4a731464110c529d0738c66398cb52d6a6294a5a52a4a92a4216d6256a529694108642528310420886528ca9735ae618c64216c4b1cd6ad494256a62d6c5252c4a9484212a636106a9ec7be316c1ad7c6518c1aa5ad483a149528875a50731d097398a635aa6b18f8b58b4a98e631d07b9cf6c6317ca118c25394230839ac5b9ce6ce939ca307358d735aa5296c5ad8d7c5cf5a9ad6356c629895a5496b5cd51d6d5b16a5b58a52967435eb49ce6324c752d4a420e619ce631d4a529ad7bdac531ac52daf842338bd8f5b1cf6b9ae625494a9d17ce307b1ec5b14a5a4e652dae635cf6ad6962d273a14d624c531d2852549318c5321074a9ad5212c51d08525094a0ca000a5 else 0x6b18a6b1ac5a98b52dab5358c6ad4b4ad295a10841863328e84250b639ac6254a4b1ab5296c535ad631ac52d2b52d8a4b5cc5b610852d59ca128bdef7c251846508ba0f73a0d83def6ca0e6ad88531ad735ef7b5f07b18b74e729ce54a5693a56927c6508ca55a5f3ad6b19ceb56bdeb6ad2739422d6be0d8465294ef6c5f17c6b18ad2d3939cc42d094212962d07218e951cc64a0ea49cea5a5095212a42dcd7bdac4944320ce3314a6298c8398e741d0a414a539ce941d0849d2b6b5294a54b4a5284ad4b72e0d6ad69421484a52941106394a62842210c22104c741ca93a0a41840120c4228c85210a95b9ab5b18d6bdf08c60e741d284293945cd742329ceb394633a5ed69ce74a46b38be0e62d4c6b5ae6318d7b9ad731696b9f17c22f7b1b073a0d7bdae7b5ee7bdf08b9ac4a128394c6318a64256e6b58e8396b5adad000d5) else (if k < 15 then 0x5a98e84630735b06b5cd6b1cf739ef7c630a4a938c210739cb635f06b9ce7314a3a5ac51ce94ad4b5c1f07314629462084a5314411148518c6008ca2118852910649d4941cc9499084210639ce631d4b52105198e4298a520cc84a54d7356b6b9ef63dae7be30835ae7b58a6318c6358b5a98b4a5ad6b5ab5ad69418a6398e6318c74a5693a54a5adae6318c4add0846517cab39d2b69d25293dee731ad6b9ab5a54949ce841cc752d4a524c631cc52188210cc6394c521cc84258d73def73dac6b5ac6358c62d4b49d09424c520ce749ce83a10c5a90841c84529494b18d7ad6d52d6c529aa629096ad694b16a5a58b4256d6ad283a169418a1294c94a9ad5a5473a4e32992952d464a0c5420ea5ad074ad6a5252d4a14b6b1ce8ca95ace1373dce6b98a5ba0f84e728c2528c6737d2759d2d6b52b6a5250842309c18e5b9cb000b5 else 0x84272839ef735cd729cc739ac6ba118d2d4a56929d2959ce73839cb5358b6b9af6c22f841d07c22e7360f72d8e7c2108be3493dae74a53a52d49ce53aceb49ce0f7ba107be328b9af8358d739f08ca0e84e2f7356841ce529ce62a4c839ca7298c741ca65296d741d073e318c6528c2517a98d62d6d6b9ce7b9ae7c2108358b7356c6396a41d0820c82194e742dab739ac7316d6a98c7358b5b1495256b6adce846938ca317c5cc639ad7bdce8c18c635ac535f0739d0741cf739f294632a524e639ee6a5ae841ae8c62f73dee731d08356b5316d739cf83dce84a508d2f6ad6f3a52527c652846359c6108bdf06b5ae6a948398e831d4a4ad8e73dee7358c6a9ac631cd73a118c69495292945cf742538ca2f7c22f6422e63e0d5b18e8ca0f94a118bdb19ca5395675b4e707bdab62d4b4a128520c63000310c6641cea5256e000e5)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x6b5af8423083e0f7398d5a56a535cd74212849ed8425393e118bdcf6b96d6be317bdef739cf839eb5b5ce6258f842507b9d08c674a56d5946118c1f08ca949464f83dd28c5ef7b9ad6b5ad5b18e73d8b6bdcc6ad295ad8b6bdca41ca63990731442188800002018c83110e61148429cc74a54b51cc74adab62d8b5b1ab5294a4ad6b5296a4a90829863298e7425263a528318a43212952d6a4a9084a94a5b18b5a8e5298a419483114c53986120ca63190951d096b9ce7bdac6318a314a752527320e729ca64214b74a53b56938b9cf73e2e739d08c6306b9b0839ab5210a6b58a4ad285b14b5a96c5b6328c1ac5252b6318b7c5ec6b1ad7ba118c1ef6b58c5a92a5b18e841ec5a98c6adad6b16b7b9cd62d8d6b14a3a14b6298d84a7183a108464e7bdf0846529ca0e7b5ac6b58d5b5ae83e2f7c1ce6b5ab52d6f7bdee6b9ab000b5 else 0x62db0846108c5ce735ec4a528419294a52a5b14a4a12b52d4d73188390a6298a73a16949d4a5a98c7b5ed6b16a4a5094a96b5ad8d6b56b5a9ad72d8c6b18a5a54a5b5683a928421085a9aa6362f739cc5b1a85252e8c25283dce731ab6258a521263a52842108421294b18a735ce7bdac5a52c7316b52dac639d0739ef7a98c49d2b5358a5a96e6bdad5a9ab6b9ac62d4d6b58e7b9b0731ad5a5ac635ce7c9ec84a0f841d28c20d6b5ed7b1cc741ce841f27c5ee6b9ae7b168421283a0c6425093998b4996b5ad4c73ded6314839d4a5218c7314d6296d7c2119460f83dad62d8c62d6c51ca3194c6290ec4a92d6b9cc51cc7418c529cc54254b4b5af83dcc73dee6b9ab6318b63a108c63594a54ad273846728ca518b98c5ad294292849ca4188211a0e9429494290a5ad4831ce628c4019462298e95214a4990b635aa7358c000c5) else (if k < 19 then 0x6ba0f83dcd73a0e7c695bdaf7ce2f7b6337be717be317bdef38c1ae6b56c529ac529af739ab52dce7314b6b98a5a98e741ed639ce62d4842d6b6358f74653a4e738ba2e742107b9ae6252b5b9ce839ee63df08c62e6b16c5be349ca74a42329c67194e529d20c5b5ed5a5075356f5ad2a6b5cd739af7c20e7be709c6328c20d7321184211952d4ad6f6b4ab3a66f5be71694e32842128421294e518ca908c60e841ed5b5cd7be3284212aced6ad6d5a5ed4a4a979d67293e30842118c5f073e30941ef8bdec5b1ae5adcd62d6a62dac73def7398c841ac7316c5254941c61084022106320c641948531d083996c731ce7ca728d273ad294a5f15ad295a62b3a4e319d275b5295adf3bd6b16b56b3b5e959ca518be3073e0e939f08467193a0f9420f6b18d639cf846107ba318c632b5652941ef8ba308c20f741ee73e529420e000e5 else 0x4a10751927398e62048328c8319063214830846218c2419463214e93a0e32988529ca6320e85292b5252a5298d6b9b083e106be1293dcd6be31841f38c694a5af7ceaf59ce4f7b9ce846518356f83dcb6a526398e6314a5290e831ca51986529d284ad4b5ad2a5256c6b5cf6b1aa4a14a41d2a5a96c62d8b4b18b6318a5adae735ac6318d5a52852d6f83dce6358b6b98a5b18b4a969428e5314e73a0e84256b3a94a6398d6b5ae62daf8460e739ee7316c62d8e6b9495a4e742926218841842108ca6290c84b1ab52dee739ce6b1d2841cc7bd895b18d5318c62d2a418e52084318c42080444a96a5290d5b1ee6b5eb4294d5b5ad7b94a4254a4ad4b5b1ef841ef84a0c635ce7c2539418c739ec742539ce938b9ed635cb5a98b62d2a5218d6b5484290a5316c62d4a5adcc5adaa52d4b6a96c6b16f83dce6b1ac6b98c6318b000b5)) else (if k < 22 then (if k < 21 then 0x6298b5a927529285b1af7be3272d0b629285a96a41d074adac7356a4b18b6b14d52d8c5296f6b5cc742327c5cd5a98c5316b5310c525094ad4931884398e8524e65a98d6b5d07b98d5b98d73170735cc5a5284258b635cd62d074a52a39062214a4290c328ca6314a53a52939d2852d495318d6b9cd6b5cc6b16a529ac6b16b5294b5a5084a52821485310a73948211081008653a5086316a52d8d5b9ab62d6c4b5ce6b9cc7b9ad6ad284a5d06c22e6356a4250531d06325273a10a52d6a635ed739ae6b5ab631ac73969529cd5b1ad631494a96d639ed6b16b5b16c6294b6b18d6c5f07b5ec5ad6a4a9084b18c7318c639d0731cd5a5274a56a51d0a42d695292b4a0a429423194c5214a320ce84292c631f07c9ed731cc635d09ce2f7b5ce84652ad67094ab3b5eb69d67183e0f846539ca548ca738bdce6312c528ec839ac000c5 else 0x739ce6b5cf8ce119ce7394a4f7c27383dcd6358b739cd8c2519ca7194e518ca0f741ae6adac6b58d83df29ce2f7ba318b9cd6b56e73df07c6518423184a918ced6bdab4a4f17a52549c9ef7316c741cd94631735cf635d1841ef842317bdcc63a107c65394a528ce728c1f1946529c9ef7b9ae7b16a6314d6a949395294a56a6bd8b5a4e952dd06358f735ac7c5ee83e106be338bdad6ad90946749ca0e735ed7318c5214b4296962d69414821080118c841908421ce9424c6210a2198e962d2939d0a5ad6b539ed8420f84a329ca729d2108c1ce7bd6c635ad6b58b5a5074a5285250951ce5219085256c531296318d635cd6294c5a0e8529af735ad5b9cd6be519ca12956d6b5272ad717b52b4a4e98b56b2a4e9293dad7ca0f63e7284212ad697b5295bdad2852b5aceb4b52939c6318ce52941cc739ac6b19184a2f731ad000d5) else (if k < 23 then 0x8ca6f739ce8bdcd5a1073212a52d6a635cf7c5f07bdef6b5cd84a74a4a4f83dce7ba0f731f16b1cf8ca1084652a4e73b4e5394a539ce338c275ad67383e10956d5949f0741f07c2308ca93a4e528ca4f7c631945ed5a9284a54c42dae5a5494216a429ce7356c62dcd7c5cd7c653b4e1294e71839ed6b5af8398c5a5294a4c63a58e739694a92c7c6508ca517b9ad739ef8c5f18420e7467183e139ca329460f7b58949d2a6b5896296c6c635a46109ca328d293ad6b5ad295b5ab7c56938ca12946117c6109462f7b9f094a329c1cb3a98b5b1ad62d6a39c83000223950b4a9ce7c1cf6b58c6ba1072d708c21073e0f7c1f384ab5ad6b4a5ab39d6b7b56b5bdef8bda949c653a5674ae2f5be2f6bdaf7ad6927b9ad7bdef73def73569290c941d284b9cd6316c5256a424eb4212842d484a90a3add18398d7358c5a54a5b9ef000f5 else 0x5b16c62dad741ce7c1ee841ee73ded6b9ed73ded735ab6358d62d8c631ad7bdcd7b58b5a9495ad4b6b590839ac635cd5b5cd6a92742d4b62d695b58a49cc83a5284210841484014c4190a73a58d6b58b5a98b6c1cf7c2518ca31a4e959c632a4eb5a52738c6329ce51a4a53946309ce5084e2f6ad694254b5a56a418e94a54b5318e731ac7396c6a94c6b18c62d4c6b56c62e0f742306b5ae841f19c6118396b6b9d06be117bdef7358d6ad6a4adaa5a9275a98b6318b41ca7429293a52832107398ea5a96b5a56b6314c7b9ec6316b42526294e6418e828ca7318e74a50a5b18c739ce7398b49d2d8bdae6a96e62d8b5256d629294a14b52dd27be106c1f18d6528420f7bdab6b18b52d2a52d6b5b14e73632845cd7316b83a14956938c1cf8ce528421184e539dad5ad6938c6b6aca6f7b9ce84631845ef73dee6b16b5a94b000b5))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x6254a5a96d6b58c539ed73e508c1ce6b5af6adee6b549398e64a52b52d8e7ca2f6b98f6358c639ee735cf8c2107c20f6b56b6b5ce7b9ab62d6d62dad6398e735ad7ca128ca71839ae7ba1094a2e73dce839d1735cc5ad484a98c6356b5258a420e721509425283a127314831002120c4210c85414e43258e735cb4a127418e94290b4254c72dad6b9cd6ad4939ce8421075298a6258c7b5ae62d8d6b9ce7b9ce7b16b4a94b632108465094a75b5ad6ae2d5ad297b5ef5a4e74a4e508c273a5693aceb5ad6b6ac60e73dec739ad6b5693a5483a507420e74258c5ba308c230735ab6b58d629883a56a5a92c5b6118c60e8be5194652841f0941d06b5af6b5ec641ed7b1ad8bdac5b18c52d694990962d4a4298b6be308c1ce83dee73d8e5b5ad73e1294a307c1ad5ad2a4a0e5314e85210a5a98a6318d7b18c6c1ee83dcc7b9ce000e5 else 0x5b5ae6b18c5b1af7be0e7ba119c675b5695ace718c2329398a4a926194c641d8b6312a6b1495318b5b16a639ee7c1f07c631739cd7318e6b16b4a0e731908420c5298ca42d8c741ee745ec6b1af7398b6b9d07c21083df2a5ad3a5252ace75ad2539ca0f94e73adaf6ade93a4e52946717c1cc631ad739ab5a906418e6390a519cc62908528c0118484298e95b16842d8a5ad6c6298b62d6d7358f7b1af7318b5a9485ad6d735f19ca2e7be517b6119d27394a0f6bdef735d084a338c671946118c1f06b18d5a94b625ac7bdcd6b1ad63dcb6b58c635cd5b9cd73df0849ef73df083dad739ce6c62e8427394a527b98b535cc531aa52529528e85290839466294c54ad074292a4a98c6358d73dee5b5ad745ec735ad639cb7be0d6296b4a908429294a54c631af7b5ac739ef84a0f7b9ce73dce8ce107b1b083dee6c20e7314b000b5) else (if k < 27 then 0x5b1494a10a4a50942d6a4a10a5a92a5b16a5254d635cc635ad62d6a5312a4a8e422128320c96298b639ad6b56d5b9ae7398e6b14a42daf7b9cf7b9ae6a92a529494292a62549631ef839cf7b5ab62d8b6b9ca5b1073a10628c41090c620c621084118c21008a64146519106398c5320c63a12951d2a3adab5b58d639ac628e73a10849d294188218cc641d084ad283a10b4a12a5a949398e84a96b5a9473a58b6356b52ce94a90962d6b5ad6c7ce74956b5b62f6a52759ca94b5ef4b5694a4630741ee7bdcd6b58b6b1af62d8d73dcb5ad083ad6c6b5ae6358d735ce7461183e0e6b16d6318b521695292941cc64258b741ee6a96a620ea4b1273a128398e72190b525294b9af6b9ae7c1ce839cd83ded73df183a107bd8b6bdee6a94c63daa39cc84a9284a4cd52d4a420c5298e6318c639d0849d0a5a1aa5b16a6296a5296b000b5 else 0x528e7318a6214842148529507294c62a107525083214a49d494a4a72990739d085294a5252a4a928425495b16d62d495254a52d69398e631ca7398a318ca32108329d2c639cd731ac62d6d7b98b525485252b5b5494b16d6356b6b16a529473a14739cc428cc628c874ad4b5a9295a9695ad685b1ad62d2831cea4a96b52d4b5256b5a90a5ad8939ca41908521484298c6398a429087310e94a52a5b9ef6314852969398c41084421445298e531d094256a5a98b5a94b5a56a5a129398c6198e75252a4250741d2852508424e4318e73292a41ce729d07420c7320e84a1284a9293a12a6b1cf62d6b636106318c5a9085292a62d6b6318a52508418e62a0e4294c8425293a10749d0939d085ad4c6a5073188110c83294e84a5494a96b6356b49d2a5290839ca40846208022110c4190a5294a6318a419528418e83a5494292800085)) else (if k < 30 then (if k < 29 then 0x4a4c952d484a907298a741cea4a0e8318c94a98b62d6742109418841844008884310a84a1073990839ce83988531884314c53a50b7c2529469494a118c23073dcf7b9ce6ad6a4ad2c6ad4a4a54a420e84a0e739d095a4c741ce841ce73a5295292741ce741cc520c62088643a5083a5693a52b7396b5252849ce94210949d28421295a52b62d8c7b9ac6b16b6b18c52907425063146219066298c5214c53952839cea52d6a5adb08bdcc741cb6318b5a927424e5218e84a50951d4b52508525493a14b4a0e85a94839d072a10841d09398c3194c6294c7498c8318e41906210c4108842084421044318c86394a431cc84ad6b5b5ce7bdee731ad841f1841f183dce73d8c631ae6b58c6b5cd5a90739ce8421074a52a49ce8314c8390a64a96b6ad69318e629ca5318c5398a620c843a1085ad6a5254a4a92a4adae6bded6294800085 else 0x51ca531ca5214c42148329886420c7298873a526418e73988418c6331907318e6310c7390852a14841cc841cc52906411082080221946208c41210a4198c83a14a52507318c83a5074b1284294a5294839cc642506524e53a1084a905290c741ce7318a639cc7294c5294a5194e731d4b6b18b52d28421085252c6b1ab4a0e85252a420e6294e6298a620c4318c8528c82298c53a0e75252b5256b4a90641d2839d0952d8e6bdcc6b631946307b14c6c1f18422e742108c5ef7358d6b5ce739ee7b1ae6b18b63148424e8418e8425095b14a4a54b631cb4ad6c52d493a0e4210a84a1084252a529494254b529494a508425495a94b5b58e6b5f08465283e0f7be1184e55a4e2e6b5ae5a5283a10741d2849ce739ce739ce83a1084a0e93a0e52a12739cc85b5ee6b96a5a52b529493a14a4a1074a1494a4e7414a739cc84a52800085) else (if k < 31 then 0x4a10529ce9525ad62d4a63ded6b5aa4a529525285254c7b9ad6b1d18358d6398d5a94b5258b529694a18d73def739ad739cf8c65395696ad6b49ce76ad6b6b6717b6316be2f5ace0d72d6a4ad284a5094a5272a0e64252b5b9cf7b96a4252c6b9ad6b189525084292741ce5314c529484314c529d29525294290941ceb5b18a52dad7356c5a98d6ad2c529495a94b5ad49421073b18d6b56a631ad52909525295ad6c6b5ce735cc5a92b5adad6b5ab5b9ee8c6329c6107b5ce7316a52d8d7c1f0845ee6b1cc5254949d0631c8628c421880009063418a631ce841d07520c62908521ce621043190a518463210c6420e95ad07394c741cc63a0e83a50639d0739cc520c8631884110c62948421065314c5314c5314a6314e95250629482088e8394c631ce6218c5314a5320c5318c721cc528cc739cc95a8e74a9295a96a49ce900095 else 0x6b5ac5254a4a54a4ad8b6b16c6b9af735ee6296c631cd5ad28425495b16c6318c6254d625073ad8c731cc6ad4b52906394840884218c8521063010a2108210006518ca73a4e83992b5b1ac521284a9ac62d28418e84a98b5254c6316d62d6a63129394c529d095294a5ad4a7b9ee6358d73a0f6b1b07b9ac6ba307bdcd7bdd083e0d6b1cf8c6507b9ce6c6319c6327ca308c1cd6298d6bdec6b5aa5b1ab531cc73e329464f8c6509469194a708ca728c20f7c23194a1284a53a463294a7294e507b9cf6bdcd7b9ac6ba0f7c1f073dcc6c5ee635cd735ef741cd6b9ce731cf6b58d6b5ac639cd6358c5a96e6b1ac62dac639af6b9cd6ba106bdce7c1cf735ac5b9cd7ca949c6517c676a52b4b56b6a52d4a4a0e635ce6b18c6320f7b16b535cc6b9ef735cf7bdf07b5ce94653a5653a4a317b9cd635ee741ec5b18f73dd073dac000c5)))))
private def errWord (k : ℕ) : ℕ := (if (k/32) < 1 then errWord0 (k%32) else errWord1 (k%32))
def anc (g : ℕ) : ℕ := (ancWord (g/128) >>> (24*(g%128))) &&& 16777215
private def diffWord0 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x10cf6f13090ab4d0a10757b3c54b41a11606f87168392186da74ceacdaa0001ebf5ecc9660519da66e9052270740e80279be2f324a4cb5d10942f522b2dd488187fe2515caab9a4af441083e736a949d647a0784fda1037b2020fb7fc4a56a01c3162c2c1d0ca0230514d9dab180b70d40f25fa9aca08ccf5b7b27152ca2515caf657a9910922e6dff4551a041473ea1a21a0e4384ba6b51703c01003efbd8b6c6d50048b7b2e7d4c63198ce470a3b1590044ff9afa7425e024b6980a8f442d81867e7835a06dac625314840d8b082807def0c6b106081befc450241641085c76aea941921e45e1b76260000b318f87 else 0x15426a35dc0ea6a0a08757767c9430128a6d61a6f67100127f74e9244bc124a8d3c2da892242a3b94e9c011940d2be055425e1d0422f95d13ce40eba2045d705787bc02117da828ccef0010af6b62e71cb0990f64e465136a0c08f3fd0a4a67e990106fff08ac4c4505b9fbd09972a0355b88bc482bb3101ce6c5eca52001a8ec57be7698a0808f7f5f4f11a22404cf6d79920ba0085ef101ce3cb1428625723f66e411936e6cc034c748453532d5dc161300c9ed3a3a026e900065ff2ea04484392bccf92487190c2693d97310b809a4365ae16111bc1823e7d4e2416801a7ee5b710416902a6fc4af838000b318a07) else (if k < 3 then 0xc4270bda381a0a24109a2751cb38c5022048f2bda618113eea813ec49732004d7ea38b8de260bd8f4406510e00417e9cc9260f950162769a16bf60a21747eb38a794088993ec5f00e908cc3713d5639ba0c0011ddcaf93514808a7671fa565042099ac6edf6bf9010bfef61e816804c0ff3d69292a182007c2f3df84f704a0991dba549503251858ec921160821f79e42fe9fc240d1ab24ee63a20841e7bc75086ae2125d613ffacbd90906d8f0a7f951b0d44f2349e423c522285cd28f63ce4401b1fdda746390902f66ce0f89e3025879a5a330e4088b1635a182138c803124c37cc1584987b47a8418000b3184a6 else 0x5000acfb87afa18280154fb83053ae082d33d0b7b25f185024e3f79dc920400f0feeb0e8df60a2ced5974d0f240613f9dc9f6060024d65b59b23e600215f46a9f87862463c99d1b0ee55004037b47cadb900a837474d12b4d8a1161ae4c4a646430aac13b3fcbdd4450b38663256704825e4de3282a8048362de8b28500380282fddf6495640d1af64b01d13c2483eb7d3c71f611843613bcbb39a44030b7c39d06a0a0114dcf3fe4bf10982347ee3a1552288d9674f5025480a33c4c4a504140827f3fbaf5c69801717a8ebe08aa60111fce1b4410000557fa3d7ac14c00377c4859f0168848f53e23e38000b317f79)) else (if k < 6 then (if k < 5 then 0x601114ceeaf29ae4810a5bf33c32bc3a91440681ea4400955f4ae9e445c0120b4df7ae286a0005f9db9ce30420105ce381e49f61a80255fe4203c43140a23a4fc77390452442db880de01063291754ddaa0055ff22e9c632420051ef8d5fa5f60801777f65e4b5000271ec861995a21131e60c8a228de780287d3c0b4b40208fcb382dc8da2891d665110d05a4885957b2751df4443b8ac037436a822371d8dd9062d580282fc36bcb000a07dca801f13d82407cb3818d22e022334c9645e3d11106aed0d71865404217b5a0188a6a040592e019310a10adaf12883216a004df7b15cb01620171de8d2490000b317a45 else 0x120084a545b391c2011f7ee8c8919404939b42356a20c001bb6414fe41c00429bbd270c7f00041ff3f26a4f4400a6fc41ce21d702883d76e03ab850004d1af4ed26ca380192f9b456cf88863721b95dd89802277d0f58faec5280af4b081858a84011afb6102a9011870e19e6193f00987f2716432561202cfbd082c45cc80127fb220c81c0025fc8e93d0f1c800236cd6db9c00c98f26301ef3250260fd9a309459c00a29d5aca14a300027ef4106992690a1050eee5f1f8100121bfc74437880803a775c085fa80696b878e10951400cb55e1da0e508006073f75e1441070e783c9cc1484202bdbdcaf8000b317546) else (if k < 7 then 0x807d6f041509166040999d65231a0400337d8cc3623c08009289f5f42a291054e182ef8061100e6dd89bef7422834562db95dc9200457facbf391400093870c5e6ed0000ffb80ad6d4c21011aa7a6b99980207f86b7dfb0c0202cddcf94d5cc0081f1eaeef6b001a0225fae5194d0004f6db2df32724920b415b2cf4940201fd5ea3a68902943d2bdcca0fb8014dbe8642d9d10810d5ef3e293522160589bbe4c60460018ffe1088ae94416174fb0c13500009f17c3e722e0849f1b736303b870878f5bca385e820261d5b67e09901041e98e6f70ee0801f7b9007a155082236c0c35c19a7b078c748580000b31709c else 0xd7572afd08d02123ce9c114d0fdc1900e090ce20c80043fe1cf50bf70210dda2f0cd7a918082ae467faeac0001d3af5d55c6c0032ff8145cb661240ac16f1b968481007ecf6638c701883e678a4257aa024171bd0d82d10202f9ad1c7055a0683d87c7920a0c00025fed68bd31091022afd6d4a3b10096e56c400434280053d7146e7e000127ff5d404ea08444193baeb9af2900547ba7c131200896d76320859c2203cdcd5878a08101543666fa92002858d78a0eb1f000017f9f3ca23583000477f5d045a01205adfb65e08b0102a0e8fb5d0d60104eedb51e21140803b6cd49a412700a025487a10000b316beb))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x1000e3ae4fc38c60003f9eca6d11010012c74f98ba0ea1115222caccbf90000abefce107b6600290790be4eec0222e94fb5d1cba0105ee745d9b7080022f4570f569e0020df9dbaf2caa0005ff1a81f982020859e58d112e381003cf047cb58564c0830e1832a64470ab8c488b13801202cd6da6aa4d4014a3ebf8a944810054a5bbb64808d0892c274fc4ec0081de7e29261b00810f5cce1693180021bec7f1aa5a0405784003da8a440483e34b1939220151f6045bb61f480403db910b6364900b2f77a8a457a0005cdbbb3408d800a6e9436350d20704f83b43f00fc2002ddbd58400f000056fca94f0000b31675c else 0x1a03653c80168a4800375e8b9fd0ac0203d974adca04843312c87d44be20012bfe9404477e0000657dfbcee80540383ef1abdbb008c4f2336203550281f0282c6266e0808e67343c6c540002ff73ba8d79810026fdfcd7acd0100eede1df05531400e1e22176a1800c3af3de6a52e80e3771ceb0422f4102a87d1cd24150000fcf887d07a602591087cf20e20002473dbfe89a161000caac26830624c25b1d806056c010b4a7474b09d00005fdef0e191800007bb91fc31f21301e4f7c9483401210c1ce5d2057902183de158408a0850132fe1820d00002bf29f3b01204003bb94c57c129500626949fe8000b3162d8) else (if k < 11 then 0x40001761aabe81c2905969fc65af8400016ecb9555e31080436eac11ba61000e5f2888d7108420793523fad880013d92547cda1800026bc5b23b2a84047bf9090860610c1c02b2f3cb842683805cd9215e800013f4f7492a20020690cb4d7510824165fe047897c5283055ca9a11cc20035b1286ea190000ba4fc75c3f810514728088a77820025cf7b5d8dd882023cdb5b8998020038ffde4f2e60808b1e2269e54f20004efc79c89581826e45f2399040224e01359d21c900004f32131632a200153fc9c38528c0832d7f32007f80015f8a04700c2080077baa3c60fe40010dec92580f800137a678dc0000b315e5e else 0x809e4869be80e000857e6fad2f9481002a9fde0de280251f9872e23a10000fc7c678b70400919a66e508d8842a23d5938499d10042670ef5b3190000becf4fb65ee408185307644b710802a13aeefd5cc420a847165a296020078f697784ea1001eff803da94000068a7977491980007ea7bf7a210820065dca4e83de0501e23efa8e724230390590e60d480087dd19b6618742c01c3fa0032c20004dc33b3705105040a6b2a8bc90c0011f6689ce8fd00006cf39f3c1be00057cc9a4b03080122be87c5584f800c32125c918850000bfbb4f650c500404dacba9010e8415428071f80f0180903f62400000b315a34)) else (if k < 14 then (if k < 13 then 0x1100a4bfcc94f5800129ae66febb5080846f7bc21e4880023bf5b24f7000007dee7011d4c1243042ce11f3440400925a5bac640001f5dbafbef60000ff8f80bdb542605c8da1332af00002d13f56ca5c0201e57ed88a760008234befb795c0021ba543d4a3a40859f7a1200848000369a6eed9f50042b21c593f7540003ad597065ba000043fddc2167e0000d1291ff58420e2d814471d57080437fb74409350000f7e459ab4580002e65543acfc61040a9990123700202a8157ce8c2000008efdf5d2980142fc82de3484c0003bdf146117c200143778dcc410101f29e40e607c00017f68e8f4000a315611 else 0xb734baeff80a00252ed451bc00080b6734844e900003984c64738e0001d7be58d8dac0443e3a63c83490100b6ff7c00c980000ed8ff21b0b80207815244abc00901f07d36c2cd0000bbd9e4e6ab920409cb6990e8b0a00847f99399a420034eb291c24d0500fa1542698b40001a3f73f320f0004fb7364817bb0004dcc0b759cb4401906e1b976a1000297e24d1d8a00015fdeef0459800a1b50f4955460000bac2ceab4b02407905d5b21090000d9773bcd3a40242edb23454c6c8003119e2f52900111f6a9380483001073e9862c1940083a52e5a744620409c171ba809ca00359cb5dfc000a315218) else (if k < 15 then 0x800958c63ffef00022bec541179f100065d3ab4ee001003ac3622ab640000c0edbf37d21001091c667eb2a900045f66e0fc1c01026a61961eed0000c56f2f34b440041d78a3b3eb10000fd388a65a5880034fef39da7000104781fa4e95800020fa3d9ce3d0000e4b6291a894000afc74934206000239fb83047a20261f514f121c04002abf89d256700101c8bc34d1800200ed6254eb58400934720be4943800077dc8ab348501005e3fddc0fd0200fdc361393704420aa9795e8b80000ef7236aa26b020035bc40e07815002299482e1680005d1f2a6483d0004ed5832b307c0001fb9b4ce4000a314e1a else 0x400b84ae5a5e9402075070e4bb870001bf9c5968d98000269a15fbb4d00103e0f60e2cc4001090293bdb1b4040b39e3249be40003d6d4556edb000437a3c91daf40100325d7c22a40202349cdd35a1124029aae03d26020189d674ea18e400a0a31e8e521c00102de5f24a7f8100145c72731e400008d3a736572c004a53956581ad00004e7af6d46446001040c13d57a0002defd2c515580001bfb6415d3700003e6dd4fb4602003d4ff1bf0f200017b329cd4352a00115f01878b20000fc90d3aa264d0022ed520c87610084d25ef9215820029bc095243c01019cb01a8e07e0001dac4b55c000a314a40)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x5fd1c156e340841b2aa45176f0000d6d53d2ed4a0011f808f7c33380002bf3df02c4c0002c7cd3972f70100626fb412b6c40213e82d71abc0000a91938aaa9c0201c573a88e8b00005efbb5949ac0003612b1c465600003469db938f8040262f71b5e1e00003c0febfb8040011bbafe541dfa00212706db47000803a24fc739a20080f27e015b60800025e0686fd6a0012ee6803885300207145ae0712f0000739ca8e34540103b8e44630f80004a399dce236c0403b2f95904bb04304247b8852700121e01a7e5c7d100088c56d7e18a000ca3f25d103f000895877a6a08800029ff7a66c000a314680 else 0x200488d25771d6c0003d33e1fcf3b00003a64e331c9401026a45e06b0c0040d21e6c84bc800056b79a486d400002f47d7f4adc0802b729215e9a0000fcb239959f80081a567105a6401009a0f74b591c0003e51f986e2a0106c889fe708200010b4c3692def0000d68867647650020ca54738dbb200010c523bd6900002f9799e89860000fa6e0bc15a800439a8386bd4e040030cce3634d6000135560ea91a40109c623a4e3f010006e3e01b0e12800c32715fc30000028c82e9fcaa0002958cf9f92300001585f33e0730000fbad55da1480003f3b8a56c320000a5bb3a4505c00013d38c290000a3142d8) else (if k < 19 then 0x5b7df193d8900815b1441674502001dff48d8c8c01016640d4af0b00103ae94156bbe00801811ff76d40440aa12793cadc00045b6be5b29900005e38b343a0400007baf42ce651000e8b1ae4e92020030d795a822c00086851b9b484c0001dad9450df900009e7671e07780003db2b50ddc120004a61df6b6944000ae15116d8c000095ac5e105d80011ce4e21a95a0000f87d61814fc002059dfca6520000071f7a27a40900429930468ce60100aad5542a3290200d47698a0ac00009761673f244000284dcfa7c762000147b030f17011010aeaf0303f0110d6a724c30740011ad0e52ec000a313f60 else 0x2000c9a3123cd2020c51682d83f250080633f5fd0c1000026a3c07c2ed0000a5db542eb4800214d2715d2b800005d2ee0f1a78000af2f0272e7f0000b6c0613d9a60100304598be500040b82e03548dc00027385997a1e080073bd863a7f40003b6f9cb05de0000ea8e13fd708800009d0fecda90044fc8021256380401b1e26a1d720000d94d3ea655c0042a3a75a313b02200557e8ca4744002891906dd05000067572c223b000022eff3208d00000df9525f22c80040d7332cec9400009a5861cf1f40002b1fa0f646100003261eb4c130020318daf5882f0000bb22608406c00020cffe560000a313bdf)) else (if k < 22 then (if k < 21 then 0x2004c0550be9cf000a2d0094f5b21900046cb2975c0400062b725402e9000024889767b5d0000729a8ca2bf80026639bbe0a780001b4e05dba8500001d966af99ac000036ddf2a251204089afd2b48bc0003fa888f66132000080ed4f97f4000253708d8de60200e961d4e6724400029f3bd3dab0000564629bf64c0041623adda577000080efe69f5700001473fb5814200029ef4c70948c0010780d27c10c0200287ec8883cc0013562dab64d40122a810980c2ec200140469fd8a400001d85a26e23800001fb3e87c730400d9d630201610002b5f01f88390c00717882a506d0000f4b51c40000a31387d else 0x1400e8bf1344ce80000c7d7146b210208f04301f0c18000aba2045d6ed000019acf1b2b580003bda24e6eb90000a15a7ec1a8800036a84556a8b00005a3e36c79c000029f15ea5a550000bd32c09e8f01003838eec721f0000fa7595aa80410130840a4e5ea00447a12e4a17341001e44e4bb9b00801e76aa31063c00804c575371760218440138e45740000f33b81c14500009d3b50944b02200140741951700003e4c63ff3ec0003db5c6cc4dc000061198ca73200c884177b304a400009f70208b234080292e5a518720000d2dbac2416000428bbd70943900406e81a90e08000839b17c578000a313525) else (if k < 23 then 0x20a4c44b4bc31400224c81a16f30000be9e6371b5400039ff0306eb700006262590da9000132000f78e90000036d487699e00003795704aa5e4800016ea68191000008727700e3110004d2621d886400818e2f5939fc0001f0e2981c7880003c7aae255c600202a8792186bc80035744091995000036ddc9305ec040323f288f55d000434c0c373518000333320c893100005f29b0d645c4000362f19b0fd0000a0451f6b3a40002cbc57498cf240082485bbe2d00403103bdbec970000cd0bb0f020010006b1dc274640000ac8d72a313101108ac46408300002a83817c6060000027175bbc000a3131c8 else 0x4009afb6230ba00000a3567e9ad000009d2a50f2ae40005ab615882a0000091415edea2c0003b6234ae672000065288a5697c0082f0290ea24700006651092f8c800c12326c616170080b4166d6b7ec00023a5183ade50000d1dbae0172c00036e261bd1b1800000844579684000322714dcd8a000059e902185d400071ca1d51d5a00002f2c89b3508020398ad85a52508400407f12043c10030da0467cf52000084fd50837c880003b63504c5000013d10f3f2b410012342d5b49500000e93ef681f400092236f984640000f5514ca712800010f1731d8330000646993960744003935c2ca0000a312ea4))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x142483f121bd8010190b1544edf000026bdf113b1400805b369502ac0802a6a00159a4c00021d0548da800010c2a931069a40003734bceae4c0000803cdbab8dc0003441009ce27800036c0453e83c0002ab997565f40000c5977f6c75c0002bb4544e5be00005112abfe6a00000ba6342399300009f8ae8715e40002a962f7cd5f20284a4290145140000718aac7530040083ee589544e0021de442090f60000e7455a7237000024df5a41cc108022374d8812940001b15b46e48c0000148d8f741de000108d4f5245f0000c344389b12c0001b40cc3b03600405c013ebe07400036e4fb948000a312b9d else 0x3832f7ccb88000134c247dacd0080d6562921ac80000e12f16d29c00908e03140aa1000025569cbe66a0000782b16409580002e6f099c63b000028aad23389e00000806b1e217000082557db28040003ee0c41f1e70000305463f275000034a2695f9bc40010a12c5ca69201040e11f1a1880000a36c0cd75c000002da452755b0200640cc371514010298b264592c0000a64a73b145400028325ad7cfe0000a28559573a440023f359d88c9020010b394672c400037d9f8d80920000f00d0fe81f000002d999e6c6442000869c92d128000051678fdc320000c48179de0740002d7a1f96c000a31288e) else (if k < 27 then 0x10998666e8b0c0000b52f0816ae1000c308a8d7a5c8000068d7252820000af4d55a7994000086467b625200000083ef5a9040003309556e62a00082660bad7844000171162ec9fb000053882a647a6000072dd8ca1cd0000a11044e66f82000d8831d3da60200cc3a61c562c00013dc4d02175000041c2ff7f570000008966b294c00005e29a31c4d4000345e8030920080062309f4b42020025e45c198ed4000230f98f5348000236cd8b38b800204d8d545a274000013b5ba4887010018029aeb1cc00004d1fa2e05d0000f732088c1140000d1d72d882d00004bcafa3b048000054c78a10000a312595 else 0xc49403efb200001c1281e96b5000045479bf9a700000ee37608a8400000cdde36b9a8000855672a865100004556fa8a8e800010f86507a25000065973ba882c000000119f6dfe0000e5323a4d79800032169dfadcc04000230d9ac6e400031844e8b1a60000717c06b36340004cd1b76e1710002e16012dd56400024104bfe946000006ceb1174c000021748f00d1c400024021fdd41c00026d891870f10000f63700883640001e8b2057cc100000352fcf72a8100281b568cc9000004a3e75571d80002cd81397c5e000033e98e5311008024131a2443000004992bc6d0680001e33299dc000a3122b8)) else (if k < 30 then (if k < 29 then 0xd1bbb046af8000178615796a7000012edf9eea2c000211aae406790000c68cf6339840003d912e6c6480000fdc61d398a80001e39418ae12000024b1f2067fc000393a0667de6000083557ca274000033a94c469b800002688d33b6900003462818c192000050e13e5e5f00002e10920d56a0000b95450e8550400302712cdd3b00001cb1874249cc0020ca613590c0000944d1df73cc00021172ff00de0000c38e355c319000080646f50b20000c85737a026c00001855cc988900008208ffe11dc0001a0363ef86000003728ccd312400027067bd84310000bb9c45c00600000c5d3396c000a311fdb else 0x10009b7fa9c00000862f5829900040992e668a0c0000cbc179366c00004ec2d9ec9500003c5d012be3b00001149a81d8a800032a0996b2160000b2b389ba7f00002861a69fde5000083027c6a75000015aad8431bd0000b750c21f6940000955962e1900200b850758f5d800002d13deed5f0200e092384752000014e4945b5320000652c5e92470008329069a410600000489f8ef3c80000dc41318cdf0100982ad6973140002c04939b4b20010a607f8c826000013ac08734830000534d84931b40000313bbcd05702001c06cb911040001d0b76ad827100022c14d1c04800000319dd2c000a311d03) else (if k < 31 then 0x78c6c748acc0001039159aea0800075ed2487a0000062670619a6800000a05d96a95c00002dd29b0e4100004698a0b58b8000114b6bb66160000a4895f767fc000376988875e5000820a52f9273c080112c6e1b5b600800e2ed10167c000094cb55358a000068b312085dc0002ef45709d5b10000793e5455040012c08d7be52600003623c17c44000089aa0d754f7000020f3378f37c0000846420c0d200002c45479e2f4000100c86f3cab24000079fb4c23c0000211b98ec7d0000d3cc16691900001c3a220585100404d9068be0e0000102f08930270000728a9e2004c0800806a52b0000a311a4e else 0x4485a25d9e0000130a81fde620000ab05c07893880013786427e32002080013d9c88400103d0442420e00003028ffc97e8000001277edde7000050b4ae4f74400022c709bd5ba000091067c796980000a55e16a58f0002d43059945e002029051890d64000092026cf454c400034210bc14100004480bb0d4c80002b1230ef91c00002131ddea41c0002a20150fcf62000c19b5e6836801001429b414c700003a91d9242c80003b0026fbc9c0000a81a47b122000039488486475000092a974311800003359060e84a00000611ddce0dc000012b7e14c22000004acfa10044000201037eec000a311784)))))
private def diffWord1 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x201003074ba2a1c0022c00777527100001529e67b96800036c24103e4500400422b8b28cc0002a1115ae2210000c853373c82a0000918de0c1f40000a2591b8c77c000095ddd221c7000001a372ad6d0000a2541b2f59c00001035c6cb62400022411d3257900043003d7a05940002a0d11f69500000484e470050000004922a0ed30000066699e9c45c00029885213905200808a695d13ac00018dcf6074d100200a04d9db2f000006011d7ecaa00002a63d5882540002201a9fec811000a4500b6a1b00003b00a4fe456000044053ade1100001126f25942e0000ec1ab1f40540001d43023cc000a3114fa else 0xa001dfea9cc0000461fa9a25f0000d1053c1a9300006803815823a000051992317894000384086e7a12000081586eaf7f400016e270999e6000083a26c35748000324867229bf00002bc39df0698000094ee4b119000004297b5605ec00008be184016a0000f8d2454e54400032434f3e93900001291e57f48c8000082113d9130000018ab87340800430600dc74ed0000330341f93640000140fdba4c60000582c25542d02001499ec2489a00022128ce5121800024208e17c750000994542ba18000032360f4484b0000c10516aa0e800000e0ae0fc280000a723315504400001a43e4a4000a31125a) else (if k < 3 then 0x940973fc9b80002a551552e58001084a23909910200206c7942a2d00000264f7d386400034148be8206000085087cff7c4000050a7afd9db0000c2293cda71800001a0be4f1b4000031cdceb266c00000651482d8d00000040699f60400025009eaf16f00000266fb9856c00038c5efb05400000684d99d34a40000680210c91e800001d01e2942c00011468aac8f8200009ac905238c000200131a7cd5000018257e5c30400013211c99cae000017add8922540001000f5f908501100a42b42d1b40022b8890d14550000cc82764d10040010a9a67642700005e92800905000002a2b572c000a310fd5 else 0x1660b95a9b800032328749659000078058a0892400037822a6ba320000c816b5a987410004ab7246a0400002001df9d7d00000246522d9e300004a26173973c00028a1ef5a1b80000cfa3384e67440000613abe98800000d0ce0375d80001858250596600001881c4405680002824958a5490000abc244954cc00037ac1851d1a0000d10aaad9414000168898674f1000019ad06423740800413f2728c500000306a6a82d800021e93e9fc9b000046b8196121c000082034dbc7800004812a1bb19c00030238ef4452000044a47a530fe0001132466e82700005761681c0440002a10914d4000a310d52)) else (if k < 6 then (if k < 5 then 0x14aaebd2928000380563f8a3500006479830688000004a0c20b21200006b0094bb7fc000083270bd9ec00000d688ab775c00001147ee11c60000840429da6e00001282a12b5a70000ae21057c64800004a83fd517f00001aa4c57e5a40001180066b95b00400310e817524000189ac50413600004ea4a10a48c008045419b190f00002b22a42d3f00001691292e4e80000a9ac5c1834810010c688154bd000068ea1b1429c0000233394c8950000903069e32100002518bf0706f00007052ab2c16c0400d001686c490001c0003bb60dc0000cc5823a02400005a0a8b8004c0001840367fc000a310ad1 else 0x1c0a647590000014919236e2c000034580b8786400000697b94e050000004f07387d4000324041b61e50400f93cc00472810000051e19db900000c2152da6a4000290c72f29940000200885666240001a0920f6d76400002048a79598004206a1ca195100004010972d5100003025d9e712d00003524cafb4580001840675a9050000a25a6d243c0000140a81f4cde000002192fc23380000194186b4be00003921c6df29c00024606fbe89100002c60933d1f800008112bc88700000c0e86528178000208bbd7644700001535b2e00c800025041fe182000000801e75c04800011144acb8000a310871) else (if k < 7 then 0x41a815548d40000c287022e25000011822f388540005520319da0000008a6043c77b800006895bf41d900002021d5f272400010c84b7d9b5000164049392688000120084cf19500006930228961010008103227d730000860a14b458c000270028d81551000c78520164f40042a0931c052900000f40bc3745400000889a611090000c7800c7d3d6000140883670e2000072042b6a3400001328ec570ba000003010cbe2b000000d1d7320990000394e03c221000003dd1860c6e0000441238281840000a4870818520000323aa18c0f80003a170474c270000d68a65a603c0000050a5ad4000a31061f else 0xb50642618b0000021005ada200000a0905b4b83c000192f0250dfa00004527e9d07900000200d4a11d9000040a8b0047340002e86615a9b6000060159f8a68c00014c0033a99400000480467b61c0803202896bd7000008190064358c0001253ec0c14e0000554a948f4e00000060b70ed28000060949e2b4540000440ab361070400500cc15b3cc0001dd8a6270da0000a80079a73280003a41448a8b7400004403bf129400039ec1d2348b00002780d87e1dc000214111ae867000041c2b45815802020000f9f445000094106b6a0d0400020710e482200000229a0d00540001423bf444000a3103da))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x208703688091c0802e409127e2f000042e8bc1a86c0000a40108fe0d000089a756a07dc00026200987de7000074a8836174c0000308ce6b9c000004884be0b6bc000243a014c59e00000409a71c6400003623098957c01000454e8195a40003c9003c09580000d86d76d04f80001460f3c712900020120a2cc4680002102d5da108000221445eb33c800029888e20ce00000840d7be1330000040d08828c00000c01a3da42b80001405adf249a00006641996b2140000a3357cc06f000042283ec7174000282227a884d0000732484cb0e0000108ba17c02500010998506004c0001d21206e4000a31019b else 0x43131c7483c000208a94645ff00001092e6397b804024185aa35d800204107b08071800000103c895bc00000a40c9fe6ac00039c2022dd9600000c20c39e61c0000814254bd7800000bb1a26c58c000068029575540000c2255999500000110c88725300000360cc44247c00002060d79510000084964f483f400004603bd40ee000040a0de5b37400022ae0d61cc70000080036fa2ec200101628204ab000096a84d762500000dac104a88100002610b8c71c000000006faf862000088bcbd2312c00002109c1e43d00001374648b0a00000010193641e0000a062504004400005400ebec000a30ff40) else (if k < 11 then 0x4961b48a8580000d0090ae6070200880878557d4000211535ea1e21000868061df73000025a01a6f9b800005c40a38c69c00004273b50d9400000384d56b608000022878e6571000080508f875880000003166c956000005109a6152400028743542d3500000a1c47ab488000120281d411500002290c0754180002010938f4f7000049a4039a39400001292ce4cd40000640098e3318000285145890b500005406abf92800001844259e88f000016b80b461ec0001885207646a000048a1264d1640023f1040e9c3e00000810154e0cc0000110bef402300000acbe51403800000018dfc4000a30fd1e else 0xb51386b8000000ae03133ded000020a58110780000004f39275cd000088a047066fc00002007df39af0000d9a8062d664000008a7351d88000001112cee5e400000063a6916d00002901823858000001902a69d5100102402eb8e4f40000722205592d0000042bbb924680001189294ad080000357900863cc000179820678de000814202ad6330000151020254bf000090c85e032b80000ca5304249d00000a0259432400080405aea287c0000040052ea1c8000110cea9485f000008d0378214000000093fb444100000041afae0c800009b8550102000006861068004400000841f7bc000a30faf5)) else (if k < 14 then (if k < 13 then 0x20dfde282c000105022246000000a32154c87b800010648e861de0000c0c53b2872c0000930f1861b900806032140c69c00004053ab95970000424074ba6200000408376517b000019342a0e5a40002348119dd5600002b0c35c350800002184d6793100009800ef7848000010202fe29120000a20219d440c0001012b3234f300008a48543f380000310444f38ce000074b2869f2d40002003186c0a900002321fac725000001009a4448a0000410a1b8f1e40001092eb604660000012804d6168100621110ec4430040400c0da20cc000084c02b1425000095c420220500002580ca5b4000a30f8e1 else 0x400f994fd000018006739fb000000242f5d7ba000039194145cc00006c80010cdf80005807a3fa6a04002a001099730000000402bf78c0000a06a3d45bc00004e1421db590000084263502ae00008901127b49000029301e0d9c00007e140321c8c00001a03e1b626000128846531030000898046567a000040185f8739000004049b441b0000026039ca8c800000921b5e45b800020287b832a00000204bb8f52e0000e1408a168700003b1444813a800015308a9a18c0002409d2e50a000010051feea3d00000008bf2318900004a9234607400005003eb681c0000220255e8000930f6c3) else (if k < 15 then 0x10299b32fc000004a01a13fac0000c0412d3bba00011142fe31ca000000242ddade80006000a59eeb800000200fdd7420001509785278c00001012eec6be00006800963e5b000014240a58eba0000c84290994e00007804837c9e000011602e194b40001e0251cde300000b02507570600000200fcff7b00000103bac0b9c0000000d43f1b60001491ac4a4c700002404076a5d0000300cc8d12a8000100c04eb93800000081aa6e9000009075e80a3e000001485ea71b0000322088decb200002a2dd6924400004a40148e1b000010a1cd4a095000015e688081e00081001e6d0000930f4be else 0x80286195f30000401173cef540001240c8a538c00002025cd5bb6000009848cb3d3000018800552e68000128c495eb0c000111043cd976000000836ec8b4000018a066c156400020a01ebfa8e00012802b7cd3500803000030d9400005861078ac540001882255460c00001928624cf60000082273c87400000131bcc835c0000020db56990000080186704bc4000016a2c115480000890442fa6c000050110de11c000148a878147c000022c14d1e3500001445313e95c000062a34004920000082663883b0000080a6f571500005042099007800026341880c1a000081051750000930f2b6)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0xaa0d545f5006005c9f7cb000e0efa3c100128fc30458e929d9ca40131fe880482b8372d6a0a8165836008ae9bb981e0fc1e5824081bb2ea04180ba35420009f5eb990108ad0249c614744ee28242b5fb4ff50452e9077a0481e93b8008355cc1a390224e8cc084484af557cd142263a71820229651e4c4390fa7c0011ceea374014892e1800071b588a4a20918be4104087f401a8815b6e508842a68af81e40039d76000920f0c3 else 0xa640189aec0a01719a728a08298f3780012ed85b000b2fa84d002211580e544893276b080010afc37980100d83b7821471ead7ca283485e9f00485da5412058d1009ac84825a3c96d0601b0e26228964330441608b9e79c10c3663b8880631f15a6082b5640c5206b4ed05925255a802840200ff252a230d9cd083a0829a1d39898a765118400a16e14aaa1815c4e44024d7da019059b0ae4078a5218a1c1a12318884000920eec9) else (if k < 19 then 0x3010c366ec8000084055fff200001224e8c236e0001800042a3ae00000028efc5cf80000d80602ae4400009b22459afc00000010394d7500000400e8d9b50000461a38a4d5c0002001037e296000106606cd53900005980b64f9280020000676dc580000140aede20c00012000d7fcf60020504016837300007101204e35c00004013a7a194000180b04b46b90000803079c15580000c40412a2800000085175a1240001024656b880000030804b7c3880000d0a905518000032b4c8018960000488437303c00000401d57117800040009ead088200110230d741e0000900447f2000930ece1 else 0x14012f78d89480683c69080806f5f2c0d815abb84c20014d5bb80a004145c1000eedf2be08006e6b542210442da4400c16794e8002677025e948d42231e040151ee888088660cc1a0042b7a1f24240051eed0cc0a3836f008532d8b4220f49d05780841628eb015001c6852204419db256a10013e10f0080cd1c7b1204c8db36240855f716c0406cad49d4424d1983d0806c1381890c84c200954016baf4240c0672fc000920eafa)) else (if k < 22 then (if k < 21 then 0x412001c0bdd0000490034216bc0000028134234c000100207f9f9600000608d8f6c30000506101ae5d8000041d03016d0000140121fc95800001884c272a4800000043df24f400001013cb365e0000700105fd20000090020a948a80000020efdd4140000040ff3f1e6000024145ac4e400009e41601b680000102143f030c000040423fa56a00003080c176a7000012026c604d8000240153362340001822c3c10f800008000b11075800000453b9a3100001848250a9500000208c35488c000100825e1439000080aa700515000040800e37874000048d221681a000080813d2a000930e93a else 0xaccee0800000026ed0ed80000402191ff500000902d08a39900005280a517c480000c004235df800031808f366d600000041495b61000060541e0ba800000a0665f14fc00000082dd6a6600002a31dccf1e0000002820c78a0000400102dac24000043028c75f6000012036410f0000064029a376f800010d06e83b380001100082b18a0001082a19d4b40000181087e652800000502eaea5c00020010d9f91280000500220a7d0000810cbec136000000a07e551780000926bc9809600000523f1583a000070808c3116000010200f7287c0000105766802000005205a5b0000930e772) else (if k < 23 then 0x405030b2db00082cf66ac0690c95b391702e8078a520228e8be0a00309f5c260020e16c8c4113b635300427989a38000cf3c4f081225cd65a3380a0651e11320c098810418e9240a0809f455e642832134e5c4240a036ba50243f8b180881a715740119b862acc52018134e8400d35a244009078650c101123887c90216c5636285a5207965a882427890118202443d490003731810e95d0487620818e50200a41d536000920e5a8 else 0x240840cedc800d96706ac90814a3b3c000576f39110110b46c2822015935e97202816ad441008c675f04112d87a8928468785080925d4426840202edf269864260a8a8208c461428103acc81f801027efcec442b99b06c88a67e09b1980000ccd780c89d032ad0040982f5180401f9f258600752f10ea4015aee760801b2ec3480100f2e97840891b04a51cc2e2383d30212d8e168509f22c070000321d42948cb3144000920e3e6))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x800c5a33cb0000008723a86200000480a21b6f60001002245b16f00000300fc16b10000093144c2d480000a2530b2a820000082475033500000030b404960000120451dac74000000126cce24000002035841090000001560ca7e8000180421823cc00001046cfb9c400009005256ad40200004ab105620000084295282dc000200c06e0d540000900149de9c0000a44c1f9144000040148a811f0000000001ba8ea000042c2b3246400000240713f2b0000440921d0920000040029e4c7a000150012a2c3000009010284f11800002102fa28580000802352181600000411b224000930e221 else 0x40e596d58200bcefe6e0408ea7b1801017c57800100fc4eba400495525a00200991ebec40929d74e10d4e5299e580a2cf0ca8420e95b23400a1264d0f4880582c818008d1613e40403ec31dc18416438e1c1041a2b69408123563145001abbd6ca1893c46a41480c0104d840228faa38820f63f0f865000aac6e041c828330aa4a51b013c1101ae508600017d5a380508b2551500e85b0486d0088fe7414000166ba000920e07d) else (if k < 27 then 0x237f5d200000810664e660000001114c331c0000008b73357f000049402617b80000510024fd584000000035546b200010802906d4d000082041d58a00000780805ed4b80001c18038623e000084093a751000004804b28182000000283232be40000c0293dc1d20000040163e6dd0000401201ed68000000005a5fb14000225c0400d6c00000081ff3ea60000680814824d0000201479cba240000480a23bcf400010c10f4846b000070400f1f2d20000810064b92c000000041fa88200000000d0b03b00000184aa4e16800040041bbb878000200859fb81a00000308bc50000930dec7 else 0x42a23dc4a20029eddec0683813add4048ab11601800c3c1aa8320249252804261b127d000adeb12f0180d05b91aa18004745510a1421a1082057d52f81802015576c618309137988ca01299c800a2610c4080867e35b0001a0c22b880135bd53e030178e892000239e04480001a7a20441130e44e81409d3646584142d612b0c0032cf1240240f2187c008082e43605409a84154880b43e8651000a3541c5300c036000920dd16)) else (if k < 30 then (if k < 29 then 0x120f0dc6a2920d66dec000a2b72e2004142b36800215bd4ada0500e04d400042b20a91100063473d00443638996011c64448c0001b5b234044358350d3204c8dc7e9810678f3b480817549c20520ea9ad2d0022f8d6080413934ad40003f965542408c9229e404037a2490081a43c218008b8ec0f400ccf788691210a8e02e80053a72940030d00408c19c12614361014b7e3129000a06b06c44000ccc22a0285bd2000920db81 else 0x4649900c7000011016c4ae0000010800a49eea0000c8002db567000002024d7dac800010206d0953800021140843a82000090910a51340000080576d292800000006d30c74000012c0ad321c00010920b441010000422011c17b0000100066e63ac000004132131c200002211c0acd400801800476e6180004900328c2dc000064268ad14c00010100faec970000100153ec45000001096e021f8000000435e3ce200000000f5da66000000216e5f2b8000000012dc93c000240413bbc7c0000040182ce3400000030d74f1280000024494b0680001022a5c841600000060231e000930d9e9) else (if k < 31 then 0x10081d15c3000000a12e165e4000040621e16d8000080515a835f00001200207daa00002041673ed0c000211016e36680000880921e52700000620e0d78c000024104a5642c00020200f8520000000014ee88f4000000a255557300001000c5d836c800000902c219e00008991600ac000000801a6b85a000002104cb12a40000068371193600010100832a91000081206ecc41000010082fe31d00000000065f4d6000100017b0062000000009e2e2c8000000073e214000008a0a20e086000103003e60360000109aa0051400000464729b8580000400394d8160000180451a0000930d84f else 0x12812cb900084545da408208692c10220e1c5530000bd5aa4820061485085462ab8a605005caa9220045c4388b10082f5e4202043818dfa0285517aee0010c089738aa25041364918a8645920040a89cc0442882c659100084852a8004035bd3e0103287c938c0031f642200665881e0300009a4deb04800626200801e4a2c90002b22144400289748e803815c03a001199cb1681005ccf8811c12e00c20c103a638000920d6be)))))
private def diffWord2 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0xb1302240c180807e67dd42010b4e2d40055b4895d2002106da98080537fd150000129a7c32016c4b30070380dc9000411a7045802a1c8561202016cd8fe050072bb7810824c29390810a1861b20205b170cd40808e1b60a1081c532d0041368c5501100622a9e0400b2384aca40b52b20c1321c898e88149562066800803222f0000173e15402a22d509081a158103b0560a844173100047b88012c2792c1e1449422e000920d543 else 0xa4875b480005042629057000000202997ea00000070091f34200000282dd489a000001004c954ac00011002459a4000000a8df5430d00008020a5d180800040000c36be000002043da7dd0000092040cead9000002001c386880001060d28d30800000200a47d70000100129440ae0000220c159150000000805b2ca540000000292151f0000209005208200000402cdf43a0000508001559a0000084401280be00000800e66455000040048ceb24000008000ebf0f00003000e43e05a0000002276982100000008d4c60b80005100044e82c00010000d24008000000010610000930d3b1) else (if k < 3 then 0x1004c340b74880356a58080441382ac2121c4cd4820025a2d9e0400094f4cc0426818252849260691a502006888800027f54c0c0181f635ea0203b8f4e702484c906e0004c3ec34288112229862443990cb40000db3b549a040c86a6c4083202d220040b54c87410282843e800052c21dce08a0b44ce0844d2085c022848422948402a0611e18014548760901f02e2e0821a50911425042048581010ab841680052dc0000920d23d else 0x2482d032b2a0885343562014960869641012eeb3d0104577697800047b4c98801941c63422109c070e11504a0d80000133d2bd481031489d60a4094b8de0400f30d698844279831981021a11760410424cb20000a8aa5590000f43288960128b926421109008a08049c7b3e080015de1c410008774ce02217cc05b401222c92780012adc117208014b070c00007462e0000592f1280003a3e0711042cb0c1c0481dc3c000920d0c6)) else (if k < 6 then (if k < 5 then 0x84003272ac000048fdd380207e42a85820015253704001ec297442c1243c7840b133422020f086070148001b537a800058763b41000231dca10012658dc081448a16880007c483280131a6417c0008f586b3220304e453120005f3a6411090051210002809488108849033ecb0020d91bc02112860cc000991765b02b0710926884264219062001db90694000f2be2512040fa80c00204926040c080090c0c0001604a000920cf53 else 0x480834c6b48081d58e56e881025429e0141965b424282006c9b20a01a0dca4040bb8763620075a510e42102d0481800061413f880422ea5e44861b00ce42008d3d66b0044298b32d00001b658400b16148b60c4051885582005d40a881003d1f52a000088e0904240ad9a409000e5fa9c80001a78cd204886ac25c0010b3c628842072c69108022dd986c510000962c20809e70105424019884410039c700c00032084000920cdf0) else (if k < 7 then 0x4037a40a28400499a4f0820022da649013238f220000f4078d40200319c402013dcc60500908b6cf44000098c768420b1003900206eac1b01011042acf20804f68618280191cae00000f9755c00910c46a4848028184d00017130a44984026bd0280400e04794040273336c400388019610010c88b84000bd30520041340d2400c12a188f00102dcfc5c0081603e24020410000f80802f5505000c3b214110001b480000920cc7a else 0x24104b27a10880913f4d000845a6a522000535520800009308d211040f6c33900003fdf80000799cf3001072c8750402cad83740446bc11a000019b84c80080df3e5d410002862c8240258394e0108a4e69b10022ac14880803a81a2000129b80fe085147aa70040048f732a02049349681c126130984004a328420020011a1e114002490c880000b705400003f522100201c460c80006c22848400104cc1441013230000920cb29))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x880254f1a48000a8d350000038b5a6e20010115310106f2129200086167c6400001b9a24c0112505070004903b7f00486322bcc0204b1a1d281096e72d94088090767404e020030d204290c56e0c08c2d0ab020054f65068400781a482001a8c912411152427d0020b1193a0220581e1a40002d858c20100f0d65602014ad225c00858131042003880c721801aa8c2d11000e35110002978905c01137e8c1000019a52000920c9d9 else 0x830929a804668114aa20020036440000f39d1880801a2687040500b84100008e071f82001408cf5001e384274004017aeb7008034125a93000024aca50002b9b5e808033192d0200750a15400032714a10800746a4b98004250a3820031c690900039948791080e81a3700101f8219480030330ba020015d25490002f5424240d10500ec0040a20c68000046a42e020074f21190094640067010412d8164410224a000920c882) else (if k < 11 then 0x802832c59f00401a204e02001c8d65d0050e88721040001098e60201195c3c0013950a0c0801605cfd289242247780407064b9880826811ba20241b88d1100076c36300005391af80005a5c9680401d220ac00051142521044270aa5d0002087120001927c683200037903d0c1061279b0080346b0c40081e95e550280e121258040533f0fe04202a086a2c0900d627080070101080007e4c85d020261d4160003b998000920c746 else 0x8cb01a00203496c4cc2400c0ce5204118aab1d0408a9c089a0011f5641a00115ad9f200007860f3212116d87200006f3736400011f0da2800108c6c9025020075f940922842cc000906655700012ccea00001009e4c8000b1662410010ef010a040959047b8800923638008000099ac24014a2cc00405a1d653000074b02610404e1010c04078360710204a1c82c0120fa051001005693854000bb5a81220041aa0000920c5fb)) else (if k < 14 then (if k < 13 then 0x8e6339f88004d884dc0002c236600001763d260590c00b8c8010c68943c0100500a142081db7afa0040c29079da000274b9489122061b20500880ed00000eb416400007c36af80902d2896602001a50ac000466805288824445a64883235891400810554820080e2063d0080710d1c40801039cd0204847265b040039a92880003c59124c0233b507420008ac8320044ca221420285f1286410098c641c800836f6000920c4b3 else 0x242080809fa1001656ccc04820046582841c7871d040262088ac0000bd8c2c000bc972002081a11ef401000c9c76041068ceb7c0087b239a41001447ec7034088c85e00026c702ce00208a9d5004000a22a2000242314da0000c79a4400020b7d10014824207f00105f433a420609b899410038cc8b6000367b84f00824200248001598010810032d8470c0010a962d00012a4213080018eb86d086963041620211718000920c369) else (if k < 15 then 0x1202c475990d0023f1491040223023800040a2b150220314e8500005718c0800c66601ee0880829aed0840b6297080021e98b5c0202c12d9c02018dc0c50008f9305d80884c462c4620294094c000140c8a10800d76e4a004239b9a180000e1850041408028772020028038c0082e711944010a858b60081147852104642a023122208d08e6000356705c44807900238000424a0e00014c60054900214801b200485aa000920c222 else 0x4004acd39600004ad1c9000c1580a360010f187110002818885e0b00502bf6100126f5e0000031c8ea0020eac4700020421ab6302800871982000d744c2030040bd5b8a00516a2b000035c51480000c34a9d00104d0e4a14040a9322000087a050014218918740010b72934c0203e0a9741000cb98a6120220c84920002be51f0000e3d40d080005e44564801024e210000c4980d8200411704c10814b40130000534a000920c0e2)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x122020429000084055c6000000e462600c10769080002b7f07e0004b9213c820038499d21000808ee2012010cd6c08043142b380041aea98610215940b910044a0658000110ccaa00000c3dd3f20048920950400b3cd44a0023c0d1f820111720e8000184a06f80024e7431a0001310176000047aca60208f1004a0010422d21440812060e0000a6f805c40803f0223004044a20e00002b6704c0001dfe010400016b0000920bfa9 else 0x468d9990200a4a4a810026986420401a309190000c19e8881006621425002248c9ff1204c420f3800035aa74a0a0550a37500007881ac90014370cb0000f8f75f810898912d10110b4815202089940a00800f7864a04016788224040010090a0001c64a7d0000e3423b408015ad1a804831920c00405a99854041032a82500002ead104804214646e011036242d0224a19810aa4840010544103ac740e80410804000920be80) else (if k < 19 then 0x44023948cd0000cbd4344801a25a040801446ef8200296d47600205c963880001d521b640010f32d100043f806400900b052fc40008e296e0805129cac000021945380221d04a740087e241240000c48e8b00416a0041888050041f010030db4e2280080b06900800c63308180162895c040a33149800003f9843000208301f00203ac80d5001232485600219110249000008f0d8010678504400884a201200808a36000920bd46 else 0x9f694400008cbc7c01430a0e2a000022eb0e1000a283830000290640600844119ee0080e404f000204cdc73004035b43700013d0a9a4000171ecc81904e2895c80002850ad1048060095600019364a30020c6d94c00021b45a38002b58510688016c42780000c5e937c0003c2499820040e88ba00112998544121801624100010d310000922e446a050288d82900408e650f82207c0d04c11002c081601227044000920bc23)) else (if k < 22 then (if k < 21 then 0x28f588f00041259c54140003221d040001090800006ee27f8421104e3d00000c0e1de08034510e681000cb56dc00826c1b4080005e298e040110dcbe018038325a480080ee2a00041ad153c00828c50950014258046a100141a2100013ea88f24400038a7000200b593392016004178001012a0b00001c71a4f00012a62238a20043a8ec10022144681041a4b029000250781080006daf05800063a7816000236f8000920baf3 else 0x200151b48e80a04a1445000415516162011e00b01008290217c8002ceac3b44020064dc82203c5f0d50008001268840000c632c20031aa5830000688cb900a0c90957a020025429d80025ab53480000814950000cb554600206f49a00000036a8f20000a17c710050140c34808058651802003d32ca80009f186490041581820040470800e100004788600000cf0229400801ec0f80024920066012848941841103864000920b9cb) else (if k < 23 then 0x100184448a000049aa4342003c452090041570cf800802f2f76440041c238c1401a29dae02006c64ce00049403638200109030800035ab9700000e25ab0a800431c520000029a27c488104192a0281780a8a0010b90340800416439e00012a08ce0010180906a4050a10230000c604116001033cc09c2800402048002067411f80009ad10d80003597459800002822580800a230e0005586804800219b4c0e0001328a000920b8a3 else 0x100443038c00001a2644800011cb6140001a88d030002a9297d000841753c40809d8c1cc81100e0eda810000026a82000532b340041209d8a04098286bb0400b07f5781005a8ca94004499c9341001a3368f00003500458013116420023501004e80001aa9e6a2000c970308041433815c010256189c00216a08460040b81e1e1000049c0d42002892c580004030827800008b30f80086b720503001c9181200466010000920b787))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x420025028480005882c0c2001297df000008e86f1000043e87500017ed4b7428409019a60211b50ec6500804a05e800806032dc00090a616100004354a80000536450840868b025c00010a41260300d8c08902801360400000adbe1d000031914da0000c8466700807a272e00008e90154000240e0a0000060f64800211d101f800042310e9400288a861000052ae26804050b30d80004e9304c085247400e400086a0000920b666 else 0x92030d0fb00002d89f40000118eee80005524e600200610e10000a021dd0000519ad60000600fd000086d61c600000292c200005a23bb0408f8f0ae24001925a42010840d9b0098f5038d00003d4a85008088477d10886a467001006a58670000a45161004008915bc00406905100001c724a0001180845000008fa3e0000746936040050792d400006b32410440b0319050882320e0000bcca05000002a5000820b555) else (if k < 27 then 0xa63d868000324cc1801524481f820218210f44000840677000054acb9800135525b800807028d500044058678882251c30c000274a97600009316b44200801b558000138da8c080002b13a000d49a0930000ca584608005088a140212a1a4f40081f0666f0002d8c03380003ae697401031020ae808930664a0203599c1e005062810cc000212545aa80100b8220080262b0c8010254a840012262500c20008304000920b44f else 0x2080081bfc00208443f50208c141ec00008ce8e500208c0bdd00004130d90040ca33cf00009cbdc5810166c2b8080080f0b10400127da700009105a2100009f09a0000d31a92002026018c00000c12880020fc067e020001347800000550740040b7066a000042636401015ec657000064615100202e044a0100baac3f10825a28330200fc7d25010082361d0880b22c120000030c0e0000079b0604008205000820b339)) else (if k < 30 then (if k < 29 then 0x80026d18200026a40bf010136545e000223284e7200400c170100023b4b5800033d419c0000ab84c70000aacb5f000012532e0080246b95c04100282a72000cd8e4e00049a022500008e541180001c7d88200000a4d3e00006a4a1d42001400cde0001d64666000090a830a082444215c004374149a000102c44800207e521ec01013420d0200301045c0000c1be250100a25b0d90002cb284480820d240e00004666000920b234 else 0xe1518004100a40be0000807c1e20018a422e8400211496fc0001336b540002db459800005f22c480002d2c5d80080c002dc000257315e001182c6a600002253500000b3b5254120040d5180000c3168500006c3d3e010042ec9c80003a384d48000685c6101804c0c2c0001672093c00020554920020c45441420290511b000516f20a8000102c44a0000c4701f880801220b01000c4f8300000c4b80a00008a60000920b127) else (if k < 31 then 0x80400384ee80003b80e60802d554da2000da43d014000980c921000a87bf00044424b900000018b780000935af40000602aa20008485a3800046d699009044c38f08004107881100008b800000a266790000621075000428286f000874e46501004c3a5c0020058a550000c24c4f0000dfa046100185b03c8000073234080093302c80001f90230000068a1e000825a515040092ad0b000004020940002a2e000820b020 else 0xa92ef90081605eee00000630ea420020d5e040143003d600408233ce000045c6c70000022cc300008c50be800030d5b50400a130ae1000ca89a500058a6a9a08009248930000e3b08ba000125981000014457c1080288b72420015ba660008ea915c0000640458000041b351020094eb460000800e42200042dc39100040493380013c682800004414240401f89617009071480d2200c02405000021c2000820af2a)))))
private def diffWord3 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0xc9f6e804105361dd0000d075d500005961ce400004b1c710008400c300002125be0000a896b7000031cfae0000a1c6a70000b102a20000919a9b3080034390020200d5871004018180000042b379800047696f0805001068001237415d00024301570000c0b0520010c1e348000078564010502183350000850330018010082a0008207322010030691a0020281a13000059100e000020490a000116b6000820ae29 else 0xa0c2f402002c61ec00001b91e50004d618dc0040fe96cf0000b10cc900007342c220004d18ba40000609b40000249cae0940e411a2000084019f0400518c9700007620910002d8808a000053aa820000b8447c0400a238740020004a6f0104d020670000c7955e00003aa8570800210452800056ac481000257040400081de3602009d282d400108ca2480006a6c1a400002a913004036160a2000370b000820ad37) else (if k < 3 then 0x100080e1ea4001003ae20020a450db0000b479d280012c50c91000a850c20200490cbb00408a0ab400009cc5ac00015342a40000e200a0000044889c80201e0e9100001a848c0010018f84000078e07d01080e4075000063036f0000cf05670010d8ca5d000235655300100a2a4c02408118440800c11b3b00007b4632000482802d04042b2123000052491d100243ac120100188b0a0000321c0400000431000820ac3e else 0x1082c10e7000051c1e10000b1bed710002048d200018cb8c900108200c50000b84ebd00003295b60080a074ae20000838a8800046339f00001456990000817e91000442608b0000840587800007ae7d000104b476008084847001089221671002e0195d08808004570000eb1d4d000038a74500020244400100a0123a00405aaa30000870072800002201250900c2a719000058c1130000c1b90b20018d70000820ab4d)) else (if k < 6 then (if k < 5 then 0x9407f60040da82ed02404c15e30001c886db00004cd1d400a00200cf00000708cb0800218ac400880200bf10026315b454802035a70000008ba3010070a99a4000809095240249a1892000118f8000000ae07b0010cc4f7000000e186b00008d8d63400033025c0c00e08c52100080eb490040259042000007e33a0020590932020040a52b9100241c2041008c011880001a0c110020fc000902001c93000820aa5e else 0x8000248aea04024b08e14000340ada00804f08d20000594dca0200455cc1000048bcba1000e6a2b001400809a90200446ca1801050cb960000300b9100482510890040482382080446c27800081a03712000018c6b0800894864001245045c0010b5485300018bb449000884604300004aa03e200008833800000e04340000145c2e000029c627201013041f80004c7315800021530d0000cc24070200c034000820a962) else (if k < 7 then 0x800ee200001627db00002564d508102085cd80044da0c320004a1abb00009033b500806841ae0000582ca80000c106a3060050e998c020080290000444828a00012612830800a2507c02008855740002b0386c0000c58866010854a05d8010450155002056004f08009481480080326c3f00404c14380000e1b130000002422d00400b832540083d64198000000416802219080c000042ec0500005888000820a871 else 0x801175ea0000477ee0000050b2da00000010d90000320ed300104828cd000014a1c820009908c100000852bd00002599b6020071a0ae82000d18a500006d439d0000a9119700008c5092010046ad88020074347f00806234770800a5a36d10000323660800b0c75c100046105600004da34e080180b8450000a8273e40003044380008f3a52c0000aa0c26000077c01ea1410c801100029bf0060000003f000820a78b))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x1682dd00001b14d70000e68ccf40400310c80000a141c300004810c020000486ba00008821b60000510eb00024b8c9a4000045a89e4000236995100081818f48000612870000ed7c7c100288c972000008256e02006196650000c5785d108020185600000206530400898f490800520243800005263c0004c13134040018d92b0000c854250400a8691c0000959215080040811010002d30080140088a000820a698 else 0x9202e200005632db02000d2fd10000d061cb0001a914c300000095bf000013cab8000418c1b100005083ac00001fd4a3000867169900013c4891040001348b200009b0840021910e7a0000534874080081dc6b000095a164100103005e0000c8085a8410112850001003804b0001265243000010253f10004015390100980833812020532840001646200200845119000098fa10020088590880402881000820a5b6) else (if k < 11 then 0x21b08d100000385cc00008ac0c700000429c300106904bc0000a05ab602208190ae0004a310a700205c159e0800451297040849018f00000ba189002094c980000044b07b0040888773140480806b00004004692020898a5f00004a105b2000920a54000074614d0000998946000033b43e000008f23800086c232f008004612900000a43240080b40c1c000065c41500000d350e000468d80508000190000820a4d0 else 0x9a20df0000c8a1d900002288d500000b50d001005892c800005926c120009359b700000903b30028a180ab00006814a6008131289d000086a19720800a4d8d0000612888004049a1800000ca227a040030ae71400012016c0010b02165000021da5e00001f02580010044352040008cc4b00003e5c42090010733800203d032f0001298029000197a41f02000845190080a628110000917708000071b4000820a3f8)) else (if k < 14 then (if k < 13 then 0xae11d000024a45c8004004a5c110000e85b900003519b208028148aa00009681a400005420a00000357a970020090391000a13c0880800908a810000f82a7900003c97700000de296700404404620000958a5b00000b005800009334510040412a4a0001051643000024223f00002cc638040880c62f0000150a2a000808c1240000112021000012aa1b020008c314000083260e0000c96506020000c5000820a314 else 0x100009a3d600002027d140001e4ac800000470c40000ad74bb0000b968b3020040d5ab0820a001a4001046889d0000421d970000740691000096848b0000c84886000068418100104c4c790108220073400023196b4101004463000001ad5d40009046560000426c500000b41e480002304941900021c438000089a2320080c4072a000414412400002c541e00016ad6131000a3540a00001a400600008d84000820a23d) else (if k < 15 then 0xc156d60000b986ce00081081c9080210c8c100003975b80080ee0cae00008188aa00006b88a3001041209e800101cc95000048a98f00000ab289040071a57f0100b40478005050236f180003456600081c055f142080425600001314510000fa14490000958044800001183f10028085370000a381310000214d2b0000fa04240000308820000016621a00044880150010318d0c000284800700006391000820a15f else 0x40808300cb200484d0c20000a14dbb0000168bb400003611ae000008e1a9800013f49f0000a0009d00080104990000588095004016948d10000192870001144881004079007a2040883471000080a26d0000b40168000022e661000822675800009a6e4f0000b0d5470003124040000005623b0000054536800005922f0080043a280010096022020030221c0000e1c81500006a5b0c000089900700028898000820a082)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0xd161cc0000c22dc500002245c00000a8a8ba040210c0b300042c40ad0000c483a700008c4ca10000ea38990100149093000112328c40000052870800066b7e000032b078901002426f0000c407690000c1a4630040c88f5900000c2155000008c1510000cb13490600d0433f0000a6083a0020180835000006a23000108b4b2610080401200000180a1c0000b82c15000015980f5200206006000038230008209fb0 else 0x5ea2d800009313d100005310cc00102ac6c30a000142bc0004c150b50000a29aae040442b8a4000094169e01009030980000809b9200008d2c8b0000399a83000820207f400020a2790000381474002078456b0000fc4064001010a05f00005c56570002b9284e04003084480000e060430100c6413b0000a010380008f4302f820168122440001f041c80005892140000142110000482d907020000b60008209edd) else (if k < 19 then 0x28abae00008a13a80000625ca1000082a69b000021569500007c8c8d800025a185000014918000000a8c7b0000a3c673000055896c0020210167000045896100808a07590000028156040029304f000009184b0000b602450000120043000042093f000019723800012ac430000007002d000040202b00006cc722000028251d00004223180000602a13000029620d0008202408000000d204000044900008209dfd else 0x80a6c800005490c30000a420bf0000d655b600007453ae00013a5ca4000039629d000840309800001168930000c5098d00002911880000909982010038887b2000045674080025b06c0000821069000047c961040008c05c00020a5455000088845100008d4f480200d0024210002d413a08000074340200c47a2a0000b649220102a0401b00002348160000048512000008280f0020680f06000061430008209d48)) else (if k < 22 then (if k < 21 then 0x1002092cb00009459c40000586dbc0000804db7000801d3af0000b8d0a80020a014a2040081419c000024f994004089198c00006a69840000e30c7d1000240478000001b07420000aac6c0000c5546500001541604000114a590000c52a52000062a04d000002014b0000da9542000084e63b0200092036105028842c00005c52258000018021000001251d200011f114014060000e0800e396030000c0040008209c7b else 0x40001248bf00005441ba00202708b30400b218ab0000f2c9a20000e26f9800003848930100d2648a1100220682000012047f8000504479000083647300006e026d800005806800800e23600080500b5900001b0854004084144e0000c58049002038c841040080803d00008a0139000030443500048d402e000041082b0000609c250000bb101e800010301900040f00130400519b090000124105000086a00008209baa) else (if k < 23 then 0x8a101c420000104c000009800bd0000921ab70100c628af000022caa900208c10a30002a3489b00803e4892000024c58c00002003890000b2088400000a717e00082ba0760000b4576d00004c256700006b04610000a2215c1000047455100840824e000005e0490140e80041000052703b2000009a350000a30a2f0020808e28800028c022000212181c0000a0ea15000005481120020d8408050140080008209ae5 else 0x80004928c5010028a7bc10004255b40000505dad000063b1a500001510a1000070549b000035a1940400b00d8c00000229880040a002830000d8c27c0220a40874000908006f000002936a00001a646400208c825d0002af3053000008a94e000022c449000059da40000002283d00007815360000e70c2e008000542900409a0822040082501c00002a01181000034212000007080e0000ed1505000006260008209a1b))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x4130c2044030a1b900002a42b40000d0baac00401e0aa4080042039e000146809800000544940000114a8f200014438800081aa0810000dc7677080080947100004c5a6a20005500640000aa115e000041045b0000329056000094e94e200001284908009228420000a2093d0100081138000044c63200002c282d0000b4742500108c021f00005115190000208816080096020f00023c89060000a648000820994f else 0xa9b0b000001c29aa00000500a800003503a2000008aa9d00002213980000113592000030068e0000964188000022d4820000bb047b00005164750000033a6f000022a46a0000c09165000041026200002bb05b0000916255002001864f000012884b00011808460000418043040070023d20200203360000092c31200001062c04002044270000115422300003c6180000d0631100207a8a07000092e10008209889) else (if k < 27 then 0x12abc32000082cbd00001106b900000028b700000086b4000039b4ac000036e6a300002120a0060048119800006d4191000002568c000049188700007251800000393879820010097200004d526b000044c166280010305f8000109c5841001010520200880a4c000052b04602001070400100c8043a00008480370204f1832b0000848427000857621d00802b22150a00208a0d010044e8054000001300082097d2 else 0xb5a0ac00005200a9000028a2a400002bc89d000085a09800000cc493100080448e0020f10385a00103807c000040a4780000309873000085266d100005e0660010892060400082415a0000202a56000038a45000002e504a0000000c480000844343000006843f0000e0413a00000d2e330000440a2f000088852a000003142600022c281f0004509218000405a111000844420b0000d89b02000080800008209708)) else (if k < 30 then (if k < 29 then 0x709a800002f80a2000018029f20008a84980000001794000143208e000080418b0010880486000038cb7e00002991780000148075000074826f0004498168040012f45f0000de80584000024054200008254e0000848a490200c14740000021483c4000882c3500000009330000e98c2b000090042800008292230000c0411f000058401b000008291700007d480f000052a30800002221040000c0500008209655 else 0x31c2af00002472a90000c411a4000044649f000088849b0008c94392000052908d040241008700002102840000a01480000004657b00000a29760000c0676f04002298684040892060800010285b2000109a54000100704f000008504c0000ad4544004081843e0400201538000024a731000082942c002032ca2300004280204000106a19020000431400005d480d000022050900003502040000250200082095a8) else (if k < 31 then 0xd950af00008d64a800004780a300004140a0000000859d400001929740018b228d000004208b000030a68500000a2b7f000012587a0008970073000082056f0000422e6980000c21630000a22c5d0000a140598000011c5300001c184e000062804a0080c0304410000210400201848039000016a034800045422d00006018290000415c23000122e01c0000445a16800010560f00004e2e07800004e100082094f3 else 0x20041a69d0000942397000010599200000d808e0080110c88000401008520000c717d000005207a0000c04476000031c17000000a886c0400f1526200000c4b5c00000b09570400432e4e00001885490000680e4300020080400000852739000002983500001024320000500a2e0001008c290000d0542300008c021f400008101b0000485a150000826011000008180e000030280a000044090600003984000820943d)))))
private def diffWord4 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x404bd04008804b800004c2cb200000858ae00004afca500002140a2010086409c000020d297000458e08f00001c46894000226a8100004d117b008038097400000001730000bc226c0004a151640000c011600000a9495900001040570000295c5040000aa04a00001e34430000a1423e0004ae4036020058812f000055a5270000510f20000090c11b00808c081540001048100000a8140b02045ca20008209398 else 0xd919b00002850970000d9069000004c208c00004540880000e01483000000628000002b007c000052117700006691700000122a6b00000250680000a980630000a6725b080050015600006840520002144c4b00006413450040200042000030c03e000063003a0000d0b0340000f4452c00005808280000854922000084c41d00884802160000ad02100000800e0c0000816d0500004204020000000900082092d9) else (if k < 3 then 0x1b84a40000c0919f0000b84b970000c2009400808a488d080006008900016218820002640c7b0000ad0875000091c26f000084826b0000086b65000014775d0000a0625800046840528000008e4c000080894800003408440000138a3e000044203b00000065370000485033200000ad2c010008142700000b01230200402a1d00001147170000403413000030280f0000120c0b000015400700042e100008209238 else 0x1201b940800830b200001432ad00004440aa40008f05a1000004919d000072d59400004d048f0000a0b08a002030008600010ca080000064607b20001864740000800571000089356a0000713e61000088845d00104005580000d30c510000e4834a0080466242000023d93a020030003600006b08300000dd222800001405241000486a1c000020401a8000142313800019000e000024fa060040a808000820918e)) else (if k < 6 then (if k < 5 then 0x1422ac0000e891a50000430e9f00004c1d98000052909300006c528c00004096870000a24581000000d07e000420527800001990730000a4286e0000e84b660020810062014040045c0100f060540020008250400080d8490002520044000051104000002a0d3a0000438435080042182f10004b0228020054012200001d101d000450201800000110160000c88411000070b40a00004591040000103200082090d2 else 0x8206970200804892000000e18e0000aae4860000080284000058747d0000145178000000a27500004c4170000020d16b00000491670000802065100002086100000a955b0000532455000048095100102a004c000248854500008444410000a5433a00008149350000050432040002522c000094432600002ce31e000000111c0000004c1900006911130000010c10000090130b0000241207800011a10008209022) else (if k < 7 then 0xb51a50000e0619f000032c2990000832494080010ad8c000001088a0000257d8100024199790000440876000072646f000102146a010004196400000c24600000c9015b00000f025600001a5051000009084e004074204700004802440000148c3f20044090384000011133004028012e0002305827000020092400004a441f000041001d00007652150000100e110400401b0a000080a2060000285a0008208f87 else 0x6388aa0100104aa40000e1899d000001589900404b3091000089128c0000d8a1850000513080000034047c00001810790000d2dc70000021896b00000e0c660000099660000000905e0010c801580000200c551000282050000092a44a00006a83430000a4193d00003c6136000086a130000048062c00008640280000242a23000030841f000021dd1700005340120000bd58090000d00304000010070008208edc))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x6313aa0200b040a40000a1c89e0000d1919700008a0392000042258d000044ac870000491282000015887d008032017700000148740000088d6f0020c0146900001218650000211e5f0800003c590000e51951000000aa4d0000366a4500041042401000880c3a0000228335000048c62f0000a4692800000d412300005a241d00006ac1160020180012000002ab0c00000170080000124804000044a00008208e2c else 0xa2a0000010f09b000094a09600008005930000101490000010048e000032b0880000844b820000909e7b00000046780000614c72000062716b00005d4363000043a05e0040240f560000117051000008614d0000c182489020070c3d00048c42360000806132000060852d000000202c00020028280000488a230000402220000028801d00004b82170000454c11000000900f00003a27070000c4c90008208d7b) else (if k < 11 then 0x21c2a1002003019c410022349300008021900004a3088900009030850000641880240010127900000212760002041c700000030c6c0000510b66000009f55e0000c2015a0000d201550040300051000000814f000074404a2000808046008050404100026170390800061b310000c0282d00200146270000c00e22000030831d000080881a0000812216000000c4130000a14d0c80001001080000c35a0008208cd8 else 0x400209890000060088d000052c4872008004281008202107b0020980574000082147000000a096c0000192267000090606300000a815f000090765800005301530000260e4d00003062480000464443000081303f000012043c000024003a00000693340800016a2d00001a042900402206230000001320200004081c000018181800008c2014000022a40f000010320b0000940107000008040500005a100008208c32)) else (if k < 14 then (if k < 13 then 0x2000a200009dd09a00000502970000025893008006018e000050408b1200c07281000060087e00004941790000545b7100002c016d000048966700081c615f000044505b00000451570000a3c8500000b0154a0000862245000002204300012a403d00002b483700004164320000c0082f000049372700002a0024080041341d0000ab091600000533100000c0110c0000680009000082c404000024820008208b9c else 0x4498940000c2058f200000c48a0000000d870000401a830100480f7b004000307700000424740000824270000051906b00043280650000899a5e000010105c000014145800002a4253000025484e04006094470000401045000001934000028c0939400014c033000010c030000088012d000018082a0000114027000048b5209200002c17000000861400000b840f000031a1090000268804000082140008208af9) else (if k < 15 then 0x61249900001080970000280792000003858d000001248a000024a7830800421a7c00007284760000d42170000070006d1000e02067000000c46400009d015e0000120a5a0000c4845500000422520000c65d490000422445100829253b000020403900001a40350000504d2f000087002b00002103270000c280232000005a1d000008281a00000090180000302114020028080f0000fab504000812000008208a60 else 0x6269500003c898e000001488b00001c048700002204840000010083000041337d00000a807a000001307700002172710000000a6f000035026a0000d64962000024245e000086305902000900550000846051100081904b00209840450000153040000042073b0000e490350000850831010028102c00101340260100480c200000a1d01a00004204170000b4a410000001190c0000213f0400008a4000082089c2)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x2e109d00008846980000501894000499028d0400b0988500001f157d000004117a00000e2674000012526f000008506c0004a92065000015a45f000064885a010020005700001040551000021150000008294c00000a84480002d204410000194b3a00003434340000041930000086012c0000182029000053b221000052401d00000321190000007a14000001081200006b0a0b000000400a000181fa0008208928 else 0x60028a00080b0184000052c97d000080047b000010107900004410760000a01671000001a16d000008226a000084676300008c4c5d0000511a570000094c5200000a0050000008004f000018904b00008800490000d94142000050083f000020703b0000708a350000182131002004452b000004402900008080270000e46820000063c11900000410170000d61011000296000b00003118060004a8800008208886) else (if k < 19 then 0x2408960400090590000022228c00002740870000ca4481000010037e000002047c0040041c7600004a1970000009516b0000140c670000415a61000004105f000024945a0000048257000086925100000c0b4c00005438460000604c410808114538000001093520000500310000200c2e0000d08229001052622100002a121c000068a21600003ae00f000030640a000040b00600000144030000005100082087f9 else 0x5611961200005090000042c48b00005411860002100083000042527e000084967800004290740000820271000044806e00108406681000000664100080925e000080d05a00005610550000d20250000094804c0002840048100002c242000016033d00005214380000b68231000053062b0000a080280000414124000086861e000002071a000048311500000a330f000003a609000000a106200009a00008208760)) else (if k < 22 then (if k < 21 then 0x49008d0000086889000041148500000800840000849080000010247d000010047b000426007600008cc8700000a932690000702663000098405f000010095c080042505600000352510000094a4c000040564700008a00440000e6243d00008c453700000c0933200008852d00000505290000200d2500000181220000bb141a000092041600000d10120000a24f0a000002a30500000062020000400400082086c4 else 0x20098008d000000018c00202941850008214080000031807c000002207a00008494750000e8a46e00088104690000080b650200000063000097075b000024085800002c0454000229e04c0000a213460000108443800000b83d000028803a0008ca02330000224030000060822c0000800d2800008100260000318022000031a41c00008228180000408016020040b20f02101029070000006204000044180008208634) else (if k < 23 then 0x4c83000002dc7d000042807a0000a184750002008072000054126d000043416800004300650000180063000084815f200009225900006202550000438450000068104c0000180948000084a8430000900840000062c83a0000da083400000845300000802a2c200008a027000031c221020010001e0080821019000078481300002a630c0000c200090000400008000004140500004000040000580200082085a2 else 0x2800870000941482000016007f0040900a79000030247500008d0071000003006f008090086a00008300674000010c62000021805f004040005c000018905800003045530000411c4e00001a024a0000ab08444002020c3d000000023c000006223800004816331000031a2c0000610828000020022600001564200000a0ea1900004200170000018015002809400e00000c500a00003690040000020e000820851c))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x7800850000010183200007027d00008053780000818874000046c46e0000c0616902002002650000c8695e000050005c10000084580800801952000001c14e000006114a0000861145000001804300004a413e0000e4233700002a5032000001422f000049082b0000900228000000822600001a40220020a8001d000096221700008000160000226910000000810e000094400a0000209206000032910008208493 else 0x14188e1020001888000041a0840000090181000412017c010006807700001610730000420270000044246c00004a02680000362c610000481c5c00008c10580000035054000045884f00105205480000902244000061053f800022103a00001a9134010020282f0000009a2b000010c02800004800262000820a20000004461c0000280a18000040141500004590100000d05309000025080500801802000820840a) else (if k < 27 then 0x1191fc00001069e800008023c000000307600008d12e000000291b4001010035000061096500003200c400088505700000824ac0010204253000080c19f000000452c0001601238000023542000084617a00000f50dc0000882d90000220030000000006000028010b00001009540000584423000088913c0000c8286400001060b0400000512000088a01c0400c8002400022ca01800000380007208378 else 0x9010850000584480000045247b0000122477000008147400000c4270000024856b000022086800000a01650000e0465f000000205e000028a2590002820854000004274f000040404d0040432a450000202043400032813c000008403a0000110e350000540530000028102d0100a243250000488620000080491c000024531610000000140000181011200003a00b000010a1070000a00404000022a000082082f5)) else (if k < 30 then (if k < 29 then 0x20030099600006840920000b2528b0108780083000012b17d000006007b00008a05760000908872000094106e000031086a00004280670000811863200008025f80080582570000088254000070164e00003058490002808543000015213e0000460d380000280534000222202f000041002d00009a192600000020250000a806200000198b190000d08513000010d40e00004cc40800009084040001000a000820826d else 0x365186000086cc7f0000442e790000c0917400000080730000001471200000186d0000a7446600002422620000810a5e0000b0005b00010b8055008004105100009b004c00008842480000620844000062303f000025203b00001845360000578030020010002d000080212a00001010280000056823000810801f000050a71800000088160000a04412000066610b000008280800002441040000052100082081d1) else (if k < 31 then 0x1008a0000c21e830000420180000006a07c0000a104780020118073000038186e000108826900001481650000494061000092e25a0000013057000003135200008000510000890c4c000000914900000c0a4500023a0c3d000044023a00008160360000444832000031242d0000a0822900004205250000518b1e000444a018000000201700044a320f000080580b000006b10500000020040000a1080008208144 else 0xc02f000010045d40001c4877800008156b00008202d0000049898c00038102f800026205b00005110ae000010195000000a4680000004a4d0000104096000090131c000520821000020453e00002882740000a002dc00006001a8000070032000047805a00008004ac00024425300006101a100005e0436000028505c000302309000000960e00001200180000025c1c000241241000000a000072080b9)))))
private def diffWord5 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x40a0820000404a7e040020027a0000c1007700009d1071000080096e000024236900200209640000c84a5e040010005b0000100c580000024855000030d050000084164b000008c048000080c144000003a040000012063c000065b2340000000a320000c4422d00001c06280040810c22001026041c000001041a000082151500000420134000092c0c000004a0090000d42004000010080200000440000820803e else 0x21400880000a14283000020657e00808201790000900c7500000548710000a54769000000816700000a826300004a285e000084825a00002890560000a09550000008a44c0000082e470000133042000089093d000008303a00000803374000122032000044032e000024982900004010270000684621000018501d000001a2190000c0081600002c0812000022020f000022410b020010810600800c0a0008207fb9) else (if k < 3 then 0x102ee00006001d40000505780000004cec00008420d20000988590000080031800048406004000088b80001402164000020aaa8000210053000060289e000008692c00002a22380006904c1004014007a00084a00e0000062a1980000a80300040c308520000021898000020812000048a49e00400503300001402c4c000028008880000008e000044a812000040801c000505001000010040007207f2d else 0x9401fc00005e03e000801003a808064076d0000010ad4000001439c000158231000008046000001402ba000003896400028002b800028405400008105a0004010213040000c0240000510343000016097c00004244e80000c0c1b00000000b5000090086500002840b40000320d400010300240000d1183c000030a068000b022498000108810000002071800000440280000940c2800096000007207eb4)) else (if k < 6 then (if k < 5 then 0x1284fe00010933e40000908ba800000697100004082dc00010a11a800010b83280000042630000a091bc0000c2416800027052a00000054d000004121980000513318000100022800001a841000088487a000010b8e000004391980004006300000824858000068449c000008452040040581e40001020340000480a58000012a090000222c0d000060081400008e0018000029101000000088007207e32 else 0xa007e2000002e1b400022803500000900680000a201c800000525800800010ae000002405a00006034aa0200004b40200001426000000004c00008a20900000a94308000308a1e8000290239000005016c00008222c80000a449680000c4829000022044c0000000494000041150800041009e00001440360100901854000108049000026420d0000a80812000001401c00020a002000012180007207daf) else (if k < 7 then 0xa0a200f80000c021e4000820a3a000004287100000b48d8000080c79c000105a31000004425f00008c14b4000003815c00004316900002200500000a0809a0800001324000000ae2800007484000004842780000300ae000005045a00000401320000c0025e0000c400b000002081500002840270040011444001024007800010154c80040a11130000081420000091203000006414380002cc30007207d39 else 0x884cfc00010203ec00020063c00001400760000440ce400000051c00000148b600004a246700001383c20000160b7000011122c00003110d300000200a400000e833400022322400000120460000038884000020810000005041e800002103b000006216e2000908ac000008925580000a892600000c8046000094a07800011100d8400310314000042902000044b9020000204a81800000508007207cb6))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x1134f000000045d80000a417880002000ef0000040bd600108d01940000010f1000020aa5d00000248b4000141115800021002a0000000e510000242a98000088331c000051161000040553d00002a887000016082cc00000c01880006814ab0000004452000084009c000080a1200004ea71b1000000032000082c05400008d387000008800c0000005a1000000c4210000000540800000010007207c33 else 0x44a9dc00000829ac00011203400002b446202000032ba000100416c00001002d00002880d60020000aa4000140813c000040027000000064c000002319000011005140001901a000001022bc00004d016e00004c90c880020a0168000700829000005094a000020c08800000910f800010049c0000502830000004085800008000a80004100130000554618000004002e200003082000020848007207bb6) else (if k < 11 then 0x8220ce0000248190000001470800020035e0000c102b4000034035800004a22900000052ce0000092096000110291c0010000228000400044000041808200000114f800001001e80000048ba000088056c00000488cc000000c18800005d12b0000021052000060089800018554f800022201c000068482e000104444c000090147800016028a00001000120000000024000002203804044230007207b42 else 0x22e200000a01bc000100c7580000020e900041140c8000080a580000108c6d80001088d700002288a600002c813c000068aa480001150450000800486000100010800001209f80001054ba00003445680000820ac0000001c9600000052a8000000604c00000d008c000088010800068201d000085243000011008540000c4048820008000e00004022160000a008200002cc001800040420007207ad8)) else (if k < 14 then (if k < 13 then 0x5100f880000801e400000407b800028027400004114e080000081b40001050350000aa026400005145bc0000a2096800014516a0020020850000001119a008022012400038822200002c02400000000a7c00008080f000000285c800064a833000000066200000822b80000d225400000a5024000088523e004034146000002080b0004040112000020211e00004512280002218c2000000390007207a65 else 0x202802f2000048c5d000000a13880000a90ec00009100d2000309098c00000113080000a285d00004220b4000190415800013a02880000100cf000001029a0001904d1c000050222000011513f000082027800010410e400022489a00000a04310000820d5800000074a000000a0130000448023000036083c00002e90600000e1a09000009830d00000423120000010a180000400028800008a00072079e6) else (if k < 15 then 0x5400e600002001c800002303780000a416b02002009cc0000c01988000058d2e00000000db0000006cae0000a0454c000200128800034004e0000a210940001ba0f04000002c1f00000822ba000001546c0000aa64bc0000120168000020a2a000080224e000015508800001204f800048021c000031282e0200082848000110008000018000e0000d01014000031001c00008d001800044100007207968 else 0x48ec00000129cc000235236802000026a00004b14c8000082518000028912d800010005a00100141aa000009014c000030228001014054a0000400490000006811500004485f800002a83b000090087000001a44cc0000a401800002a20ab000008924e0000600094080080a100000052d1a000058842a080080a23c000040007000004000d0000488212000001401c0000800828000894000072078f2)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x9420ba000000097000008202d000021045700000002ac000102094c00008c127840000004d000000079400002a81180000b012100401410bc000028407200000010e000010821a800014003300008c015e00002000b80003040158000450028000000005000000208980001810d0801060011c00008014320000006a54100041187800020400d0000080c140000200024000040403800003e1800720787a else 0xcd44ea00006081c8000080038800026286c000088c4ce000000919400000c13100006a025d000000c4b40001522b4c000028428000044104d0000823490800000f108000040820000014ac3a000044206e0000a004d0000082597800042802c000018105200010510940002c450f800001811c00082080300000120058000341208800001230d00000a10140000448218000100082000014410007207819) else (if k < 19 then 0x1900de00001029b0010000434800044956300002004c2000020177400000b02d000048015700004188a6000026053c10010102580001007470000822088000004a104000002020000014803d000013626e000141a0c8000015b55800028402800005c014620000508780002a204c8000008018000040002e0000115248000000408800010680d00000a001600000e021c000008b0180004400800720779d else 0x6080c8000008858400005022f00001ae25700004918a400002081400001120a600001040c90000c0098a000014110800024055e800004043b000418106c00004300cc000000419000020013000000a1258080120029c0002020128000c04021000000883e000105046c00000044c8000000197000061102600002404400000238458000080209000002080e000002801400002888080000002000720772b)) else (if k < 22 then (if k < 21 then 0xa480e600008005c4001229474800000416700004040ca0001a1457c00000202f001001c0d800000055a80000a411400000e912500000414c6000034408400000015000000c015e000000103b000018516c00002300cc000129117000008902b000006904e000027008c000080011000024d81c00018c182a00002520440002930858000080109000002080e0000000418000000482000008a800072076c4 else 0x5044d200000a019c00011123180004300df00000020bc000080316c00030802c000002c553000088419e000003013400024c06400000204460000804c8400008410fc00009099d000010a037400000046800000200cc000100a97800048202c00000888520000422894000182210800002801f000090003a000122c45c0000a068900000880100000881218000084a81c000480002000008a1000720764d) else (if k < 23 then 0x1810e200002105b8000202036000001486904000040cd000049018400807002e000012a25700002204a80000882540000044066800008044b0000800094000112811800008406180806004bd000040a47200002064d4000202019800014c02f000021025800001080a8000148c920000046220000040003e000042426c00002840c0800200214000081412000006c402c0101b00028000414180072075e0 else 0x6004de00004881b00000a00b4800148506300006404be000000d56c0001690aa8000420252000001a09e00100005300000600a480000102470000202888000042410400008401f800000143d0000050076000045aad00001400190000081030000008c05a0000500ca400010051300001010a3000026a83a000030a06400028004b00001044920000900020000050483100002020400004b2b000720756c))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x2080d2000104019c0001080b2000014335e0000a5c0b0000040015c000102aa9000022804f00002250960000440124000040263000002924200000041800000a100f400004809d000070843500000030660000800cc000010061680004908a8000000054c0000a25084000004010000000221e000040a83400008ad0520000b10070000000a8b000014880e00010084100000884008000008000072074fa else 0x840d8000016079c0000000b300000024640000bb00bc000080196c0001825aa80004190510000542898002002012400008442300001000450000440184000080010400008151e8000140639000013026a00002404c8000010018800011182d00004234500000085094000004012000043202000010a083601402012500000508880000100a0d0000200018000008202800011024300804015000720748f) else (if k < 27 then 0x2821e200008131b400006803500002a216500004850c200003a256c0000a046b80001480540000208b9e00000411340001040258000208248000001488a00000429080000a0b5e000000413a00000a286c000000c0d0000200a1880004508ac000428304c0000195a7c00010400e800008011b000019602c000011204c000084d07000030020b00004408100001080018000200082000002098007207421 else 0x100944c6000081c97800014b52b8000606053000014059e0000240134000004a2500000200c8000084008c0000020114000204221000044883e001081017200000080e000002a01a80000551af000001055800002140a400025021280001a81200000116038000050106400002040b800004c0140000021024010008003c00003200600000181090000000012000100081c0000204420000452000072073ac)) else (if k < 30 then (if k < 29 then 0x9410c6000528217400001102d800002045900000810ae00000205540000444a880002000500000842498000120a12000004126200000a024100002e0b740000000ae000023041a000044003200000240600000218aac00046061280000802a2000024283c000010107000004000d80000c11960000156022000000004400015100680002a4408000000400e000140840c000001001000005000007207343 else 0xc10cc00011411880000210af800002285c00009448ae000100a1500002004290000280d4d0000001296000088451c00002002300002081430000d4087c00010000f41001018db0000402433000004406200000254b40002402d400000201a5000004084600002e107800034400d000048019600000620260001009040000048206800002900a0000004a0e000024500c00000080100000a0000072072dc) else (if k < 31 then 0x800c000ca000010818c0002200b0000000905e00008402b6080000016400010aa2a00004040d10000c0189a00000021300000408648000391044000041248000018024f000002101d0000010138000039126400000044c000002129600043270240000100844000020447c00804020d8000060019000010202e00000908500000825080000000c0e0000a89110000114880c000000001800001018007207273 else 0x2000b50a21581022a0800d20009a001013c8142610c1488c24864101050825e8a00ba02096e2000da080598080320804600120ba040162843270a194434007d0100eb12019044c2b1808440404780040e100118080c2512c41a012000710720a)))))
private def diffWord6 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0xc028d400009c0198000008072000040a46000004888b8000120116400002242b000008405400002040a4020168052c0000d102380000242c3000000408400011400fc00000001f80000040bd000085a86e00008550c800004841780007126280002230046000080828000810208d8000204218000030102a000001084c000019607000000800d00000022160000180820000108142000010c100072071af else 0x423ca000109657c00000002f800044005d00002420b4000024115c00004012a8000004652010008409c0001094524000141023000044c1c0000009087a00000400f000015a05b0000180b31000000525c000008c4a800001001480001052250000824442000110107800011400d8000200219000000103000010e804c0000020c8000048840c000042a10e0000c0081000008100100000c000007207141) else (if k < 3 then 0x4002c2000000237c00002c12d8000128556000080a4a400001325340008108248000000547000020048a0000848108000100820000024003e000060057400001014dc00020c01a0000084831000081105c00011010ac0000121140000284a2300000110420000c01078000000e0d80004441170000010a280000040248000030008000001000f000031021600000406200000c80420000128100072070d8 else 0x1104c20a437444c2ca021562588a22001410402700854b102093048118442a1210040a0047b0082e92881b0082341002648042be082161244281e044600088a1600f0b081a00103240a25450448902a0d032212aa00140040210230007107075)) else (if k < 6 then (if k < 5 then 0xc0000014257000000486c80001d085400001800a400000169380000002a6000020404a000000109200011011180001204218000422040000001047c000004a0ec00008109c000006003608000200660800c088b40000100161000440127000040204a000011088800002404f8000030c1b00004012300001480850000041009000022a30c00004023100000a08210000080401000011000007207011 else 0x100cc0000414b8400002102f80000a845b00004881ae000040a150020208127800006014c000040109400001401200000108a28000182bbe000000627600001500e000000421b0040001033000080106200008250b400002041580000600290000449148000108248000004480e8400006019000004202e0000840850000060009000043028d000223400e0000004214000041001800052000007206fb1) else (if k < 7 then 0x5c28091780012ee42458140ca80ca53d00126c00d4910208e028510d241f820c3c060c701080d89015905a02e02005a0400b000a94810127840c46902a785030d2040970160280c0844b0206c2420901001002081821401c0408007106f4a else 0x4c000be000058416c00020102c800010805700000802aa0001600944000044626800000124b0040c0028c00000041140000800a180000200420000a0197a00001108e800001005c00000822b4000080226200001184b400007119380000820250000002944000002108000000030f000004201c00008204320001001858000282308800020290d00005401120000940018000042441000006000007206ee7))) else (if k < 12 then (if k < 10 then (if k < 9 then 0xc62c617a2016d2864555080a4584730100a51020c72810884103060401fc0623b1c436a0624c400a1784212c14015200249d1a01188a11f60003a24006c1000d2802962420261c403e05805a0890720000c1000174010080040007106e84 else 0xf50ae810550100299200510020a10019342002600004ca4049040911400c6106843e50d072401ad409458a001ae0005580000b0100159690261008486600801164dca001808442a00005540009c1041098001a30822420303614c0007106e21) else (if k < 11 then 0x223c6000000d37c0000a466c800002215600000c20a6000000214800002202800005840cb00008c088e0000040118000098821000044803f000010007c00008810ec00029411b0000200633000003806000001002b800004031580001002a8000021c246000012048000130240d0000005018000000422c00000a6244000004047800024800c00001280120000400020000140302000018480007206dc4 else 0xa000be000011017400012c0ac000001005700000100ac0001405544000009027800002004e000080809800008241240001284a200000848c0000001007e00011a40e800010801c0000009835000021086400001000c400012811682005018270000280a46000082907c00000400f000006801b000060522c000010824c000044008800011048d00001212120000600218000080301800005200007206d5d)) else (if k < 14 then (if k < 13 then 0x2821b00000218950000302828000058104c000020009600002021240000221a280001802420000000182000010a0f800010819d0000010838000090016a00019010c4000004018000026482b0000049050000100009c00000901280080440210000040040000000027c0001808cd00002c00170004500026000001c040000001807000001080c008020050e0001004014000098001000000090007206cfc else 0x6202b40000a10558000110429800212004f000000019c0000000334000081a248000080b450000102086000101010400003081f000044903a000010087000001ca0cc000180018800008442e0000000c5800004022a400004a01308000028a1000024183a400000046800000060c00000101160000045622000022003c000000246800002300a00000004120001242810000002801000000108007206ca0) else (if k < 15 then 0x6002ae003350060290681cd082194200124230a28208431005804002f84281d86003940606c8086c840517c1002d2024540100a410992912022010840a1846c0000d81101991402a50404880008c0240e1260144848180000342330007106c42 else 0x4010ca000005418800025202f00000a025b00003810ae0001104150000084228800010044f000008409a00002283240002240230000062142001004807c00008124e800021089b00000090340000110c6000009000b800008001680002ca427000000d0480000850084000000110000063011b0000000434000030105c0002a000a0000248210080000101a0000c32020000060282000024030007206be8)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x510b820016e0406c4000d6cc28a0481134000268400cb402290008519884e000a0bd0842758612d20861800402f0c10590820a680013c0402501844448207c0420e90169821082a0298440084781940b4802100680154c00084000007106b81 else 0xc044c00001a0817000000142d000049095500000600a6000029813c000108325800008084900004c008c000021110c000220220000009233b000000047400000008e400004849a8000080833000000565e00002000b800001a41508000048260000008448000084808400028010f000061001b00000202320001002c54000212808800000820f0000802218000048621c001200041800014400007206b22) else (if k < 19 then 0xa602b00001210154000190528000004204e00000482960000b001200000290228000010044000048088200000480fc20000125d0000000239000021226a00000040d0000007018800040a02e000088405600001208a00000021528000084c2100000c043c0000402a6800000200c800050089500000104260000050840000040c0680000268090000020010000005481000000008180000a100007206abe else 0x64a0000010113800010202600000a0449000010248c00000421100002d009f800041083c0000000276000014a0dc00000821a8400200032000048205e00000800b80000802160000089029000014004e0001200c8c000001110800009021e00000a4036000080006801000004b800010041500000148240000840040000010007800002100d0000a1011200010810180000c4801000041000007206a61)) else (if k < 22 then (if k < 21 then 0xa0be00004a416c0002188ab000000495300000880a20000000144000024027800002204d000004a4920001424510000212020800060093d000010087600009486d40000010598000100032000001006200014006b4000088415000023022600001219420001a4047000000004d8000208019000004c12a0000401848000040808000002490c001060440c0000001014000001081800009800007206a0e else 0x2b600000003680002b20e98000086050000086409800003011240000980628000040cc1000020807e00002020f400000009e000021003a000062016c00014102c8000280417800800202c020000405200008482940000090118000100022040000053c0000004074000a0000d00002c00960000484124000040123c000000007800009000d000080d0120000b100140000002818000100480072069ad) else (if k < 23 then 0x25109a000000013400000842580002080c8000000a588000024010800000802080000021be000028047600010504dc00004011a8000042033000002406200004000c000000009780006129a8000000024e000080009800001201200005a00200000c009380001800068000010a0b800012001500800002240000080044000000088000024040d0000008116000061401c000018501800009040007206951 else 0xc8a4000000054400002002800001a024c00008001940000a00b18000030022000000824200008000820000b240f000000221d0000401038000008016c80000080cc000100118800012412d0000808854000094009c000004a120000520820000000083e0000201074000000a0d8000089a1600005002260000221040000019806000000480a000024100e0000030014000100801800010840007206900))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x200b1900154840298e904e80009a8459221202290064240617c1200f21201ca000b701086b1904c20341600012b28045020009d4029191821f2030386010652408a80241380022320003d4024580020a30100e82001438001401000071068ab else 0x10009600010001280000004a400001080c50400000284000010210000001001f800008003e000010427600000880e400000411b8000244133000029405e00000000bc00000a016800001022b0000003052000134a4880000008108000020020000010813a000020086c00000610c0000632112000008051e00000840340008100050000002009000040100e0001080014000004201800000228007206852) else (if k < 27 then 0x8880ae08354c0412890204f40029a13012a50262a1204290047fa000f01011d10603700426a1840c88805781302c6080520010a134a5090801f00c03a1208681840ba0011500842600204a4480700120c804014b2081410081e0200007106806 else 0x414a00001110530000100125000000004a0000030090000064610c000208060000000403f000044527400008000e400000851b0000040035000080046600002120c0000110017000002202c00000104540001110c9401000001180002000a1000012503a0000000870000000c0d00000c2416000041012600000c243c00000484600001082090000485108000000400c0002180000000000000072067ac)) else (if k < 30 then (if k < 29 then 0x940b200014131500000001298000080251000011049c000001013400004092500002092460000424086000048050000001805e80000282b90000a0016c0000a410c8000018018000000b2ab0000040054000100129c00003209180000a00210000000042000021047800014004d800001021900000004300000830850000220048800016500c00002200141000848810000001081000000820007206759 else 0x4aae034150010a916024e248096580122c002294c24020507a1010ec4009c8220b60041680200ce1025780202e040858a208a21039184222000203e06126c0080d09201701202a1006480010881240e40301624141d00c020a2080071066fd) else (if k < 31 then 0x1048ac4081510022900485000049e293324a08230804440804840021050011f88823c2100740690da4081988243024105a10c8a6422d1a10021a0083c32006c8028c12001610002a4000501020914920d840a1201321610041021000071066a3 else 0x4300970025201202320a2420d107c0040f40001eb4843804406c9104ca2009790002e0b205400a0a0201131800a30802432812702400d01069688002800404c00009810411020020580c2c02244000008824808c02005000000000000710664a)))))
private def diffWord7 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x1a20a94011440042808144d80109610d9184002280104483287e0022f40c11d484436003068948ab80221611062800124c11048e0001118011f4940362020648208b202413000026a04042402c580020a405a0a01001000801906000071065fc else 0x90019c41412c0d1238144440c0084200302c009e04483940016f0000d90241980103210c05ec410ae0901404802602004a01028d00410c1201e0442360224604088aa008130020244010410080760800b16001011481100041001800071065a4) else (if k < 3 then 0x20048c028110414a000503e010c760800e90009c20003780006c0200d54825801042e02025819609c40852000c2204004380c0741244c8000194000300900580000b24121230011e5000360890480210700440a2404080040081000007106553 else 0x149096010128080248004482409884021082012018243c0902721000e00021bc1253248205e2002b440415a200290800510282920045082002011403b4010680408c40301504422412043c00486a0000c000b12180818218410108000710650b)) else (if k < 6 then (if k < 5 then 0x12609a2911248002400094612208600010c02420800b3e102c744000e49501ab280310040600824b41481502432611404760027d0088e5080190000320184588200a01851080001f40023012084c0808600400a21100804000800400071064bc else 0x84190089116004a102004124007e8008f60a51c01003700006ea000d60815880212f00005e0004b800116d000aa0011501108940009204949f10d83401905c0090ae104110200212102308008504040802080d00201004001c088000710646b) else (if k < 7 then 0x9409a440b24036228249410004809200f40881d8240b800426c0900d0208190000320008624c20b48001610002b8012510448925204f88001e2100391008654004b50001486421e002a3020005cc000810240a00801000801b0080007106420 else 0x1648600010c40220a0903e00007d0100f10825c0484350080680020cc0001980503150245a2200ae801140248250201464020848008fc0001ec000392000680100ca000972182262404404880680020c00501410861830081840a00071063d0))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x101096108520008630281430800840405000431ec8a03904046e4410d0900192000b040005f1240ad0989308002590044408907c4028e10041a2000324104580000b2902120008220000440848724200b48060e002c100110144000007106389 else 0x89008e012115085a040003f02017b2040e80421c1204350440674800c0000578001ad0404561840a012013440024104044020a7c00a0e91041a30012e00005c0228a02001324202008203b0600500020948400c06001000201c220000710633c) else (if k < 11 then 0x8400a1441130422248108473400886023000805f3100ba0000745012d9a00198698ad0011568004a4004938008264012463000862100f08001d4000381440648910ac0029280002241043a9000582000a68020c42100c00041204000071062f2 else 0x8828c0201149012102123f20807a1000f01011d02823705006a0240cc820188000314922580144a4020140000285524442008810000f81011d42203482045c69188a1000f08001c92002d4010400240611080610900000000000000071062a0)) else (if k < 14 then (if k < 13 then 0x1080a52001409012688804b0308904209162002180004303447e0290f10001d8c013802406c0040d5209188c002f40005c900ca8040148243254806421908741400d805317018626100c402280682000c0ca0100844148210100120007106257 else 0x4000f8021bb0000ed044380100dd010352000d0030b11040bc0102e2000b41106a0220a001925520484000218240780009d0002700401b05106020816040054200140018491240e08092c1000a10811c500050218080220006106203) else (if k < 15 then 0x4408e0d210c000614014be01007b0010ec2111c2102350184644820bc8201690002c4040540000a8080148000a809044b000090041908002208884380142642224a820014040b2004803a1824480048721200800080e40000800800071061c4 else 0x20008840c1046141e84483a00836e0820d41129891002f00055a0600ac0401500002a00105250009da029108402004413b04006c0800d04001901102e0040580000b1100140010264000484000881810e0a0216220024161029289000710617b)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x80269400432012023232cbf8401784008ea4819aa00833008064c010bc8001710202c0802540420a010013a204244098400408788020e08801a12003010005c3504900401102002000803c00007a0400d44941000201c0a082102a0007106136 else 0x10096400324c00630892420880801810f40001ec000bb0228700400dc2005a8021335000630802b84181584982720084a800092d200f91801c0802340002640408b90401512092200804020906c0180a24080e41021009800801000071060e8) else (if k < 19 then 0x408840481014011e84403b26806e0002d80501a20983004005e2000b880b1504902788014880308480a0f00001e00103b0202680000d00001a0800322220580004a80401406042222003c4080686480904c00c08c00c008010410000710609c else 0x1208a0069090105f81003e9104748000e42209b0052b28002600202b82001680002d1106521000a0220928b002200204200487d8068d01021800402e1120500000a000014a1202084003a0000680210b34240d24000c0000186800007106058)) else (if k < 22 then (if k < 21 then 0x81009680012a10024211045400088080908011202001bd0080782410e70011b4088330288604050b6008158000aa26004e00009c000139004a41064408060740040e320218b048261000480600808400e9048149140180160191040007106011 else 0x20009a64012a108238000471208888149001141e80203c0880744830d84005a0000340c00640010c4800184088ac00095460409c04c9194402082003c0044700644c0820160220298000480240800900e1022168082208910241110007105fc4) else (if k < 23 then 0x1210fc220bc0000f00083b0000ec902388020d8000361048cd081302000bcc002d0810ac106a7022490404a1200a784101c082068300182004584811300004c480110824380200d00242c0108900821c08205a0040a0008006105f76 else 0x40008c008910024212000c020027c0010f40201e041938a0006c0090d1600580400ae9140550200a08031284022300184280407c0010f54841904402e2060510260840000f40001c1000364010540100800400e00041832880a0000007105f34))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x20871801000002004123d04007900c0e41061b0150330005628090b80091604002b00255020009c3201208022201024000127a2400da0001a00403200225c0100b4082130880224000422800695000a0202100304144a00101080007105eed else 0x2080840281000469e10003b9080700018d80001b2020341000669030bc00017ac912920014e0200989061110012084023a000a6c0200d00201982022c1800500000a00911122001e0248308040518110600a1060010080008084000007105ea9) else (if k < 27 then 0x82208e840114808a104084000227c1000f41009d84003a0004720202dc9905920023040885a2244a401652c000244880420800804020f00221c50023200825c2880a0200920002230094341028500810800001014401510001c0900007105e65 else 0x12409202411cc8a2142503e04007a8004ec1091c4080361080680204c88901780502d00005a3008a9190130802244004440020849000f80821d0c01340080650028b1001148003224c00380604580100a81200e0118106200081000007105e1b)) else (if k < 30 then (if k < 29 then 0x2208fc6003d2440e8208384040d8008740204c8404ee0044b004269040c982082412008a0489e0040740021c0428640001904006100216340248020110040420000f00023a1004b0020280008920401d406031008044000006105dcf else 0xc48d8800354805c40086f0004b92002c0008ac0202a306294006232000888221f00007c0001f0800788021c00026c0a21800205c1001600815081012c1003c0000f4042304080a000124041074011100000440010800c0006105d8d) else (if k < 31 then 0xa0008d20090c8b01f84043d0202770930da081990042af12005a0500ac0401500202900984c40488c1001110022000013e1000784100e00c01a10003382205400189a0001200012201083c0444602200a0081100a40170000190120007105d53 else 0x2280f80203d2002ec0043a2102dc830341000cc090310c00bc2402d400ca82202800029c20026900090803210200805001e810a6844097004454084132000486020f0046300104a0110200004700001c082050002104980006105d0b)))))
private def diffWord8 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x40890982fc0249e21003a4080700444d40821988413000405f0180b0008d480042808804c200094002120410a110043e4880700040da1101810082c4080502040901401000081f0a00300110501040810810a6080080000104010007105cca else 0x801fc0493c0084e8200782100d8000360010d4001342880c4020304220b40046b0100a801927001098c002420008d0609f0114700021b0109604181500144c0809114083a1100b0021240000980801c884046000082008006105c85) else (if k < 3 then 0x208a0101120286008203e0005782026e00009b9060341120620200c002017a0802d01065490109d0609190092000043e00007c4110e10401a008a2f40045083008c0040f10001c0010362028480200848010a00120c0040120400007105c44 else 0x1e8404770004d8000364100d0400b20020c61402e0100b50092a08449c0002700409800026000294000250400910002312117c1819b4080640201800045d0005510024c000132000484240f1030308a907001912800c006105bfe)) else (if k < 6 then (if k < 5 then 0x5008a464013c080a6a000cb88209000811d0012280a0c282207e6204ec0101d6048360930640408c20205688842a30044e45408d1460f00001e25203541005d0020a91109100281e0022340208592910600800b0030080000101040007105bc3 else 0x8f48803b0060e4003371800d4040340040cc000334090c0000af1100b509328c08190200230004888002105007c200dc00026d0001a941058888131140408900d900128004091000200000840001c0c4830004080110006105b6e) else (if k < 7 then 0x8400820246f40001e80003d00007a2310e42085b0100350480660888c0204968081aa04205000089c000138500250100488804870014ea4001b31222c0880520800948008f10001c0040340800604200a81a00c00001900281a0408007105b30 else 0x2042854008fc0505e00003c1021728800dc8081a820a320100632240b44011580002b0081528000a2240520222214000410080780204e14081934002c001054015090000120100222804389000604200a80820e00601400181a0220007105aed))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x8e8004780030d8011340808c90206f0089b20002b3020a0000a70800980006510088e0202102107c8911b0800690101800015c800550002500001400c0480121000a0380c00c1022248020700001c200060021108844006105aa8 else 0x2021860849000809f00203dc804728200dc2001b0000362014660c08c022116a0002c0001570104a0c04920002234400431018742000e0488190080300000601108a8005130000260080486200791008c301012040c180220220680007105a6d) else (if k < 11 then 0x141e4080380400dc082350040d1052300018b88022c0201a80006920049d8802404048a040204118720001b0300640405700005c10016088051210110010404200e0100340100c20002c80209444414104038100040004006105a27 else 0x2100ec404785000d8080350204ce080314004be0202d5040a8020290080a0000a72000981002500009501a218000820011e0014700205a000264a0895221340000100440380200d24002e102080000220420512030400400061059eb)) else (if k < 14 then (if k < 13 then 0xc000ec0043a9811d4020340020cc020b11020bc480ac0540a4408270604910102280008500020000c780001e00007a2021b10006a0801810005c884144400480811000403c0a88b0404260000800101c2200500110c02880061059ae else 0x10d8000364100d0100330200c8001312060b91902a0800a4008a700009c00126040890004230010884065e8001700421a80125c000170101548c0121211380010d0010300900a02202000008288014022034040041000006105971) else (if k < 15 then 0x44f00003c2020e8080390000e5881350204cc80032a200bc0002f8208b00882a8000a42202704009b1212180407e0101d88006d1041801005c1061400804e044109000382000d0001300000ca2202008007030210c44000610593a else 0x4200f81103c4040e9101370001d9510711000c10052d0111a90042814409404024410089100204001780005d0040700015a0000684105744414c1041140103c0000f00003c0400e050030011894422140080462040000000061058fc)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x800f00003c0208ea000390010e0026748100ca040301000bc1102d0010b3200290484980002644009000223c8847a0201c2808640021802005c208152000508801240063c1880c04002c801090244188010444000880080061058bc else 0x8020e8010392000e0008370410d4108720020c4080301022b40802c0018a802068008198221620041800021f0c00750201b0c4060000972808500801342603c1000e2000350000c04002c40089020020804060300104c8000610587f) else (if k < 19 then 0x400c4000310002c00012f4400b41012b0110a400c2700009e00225000192022601001780001e800471030198022580001624204d0001210104000c0e0000388020c00012e0200908002000008501014300030084040080006105843 else 0xc80828050f88881d80023a0010720600dc0281a80483391085e0800b80121600102b80225080009c0101300002631204504107c4000f40c81a00083208185a0200a0003120600208200380804600008b20a01010021840441c0808007105811)) else (if k < 22 then (if k < 21 then 0x60848840fc0489e04043a0005708000dd0121a410131020060a020b404815c408a700804d2000911201084441e0204380222650080b80111581902221003c04106e2000a0000140040241000408080620200800020c40001080200071057cd else 0x44c12002e8406a8840281010980002608009442023400284008206400740009c08006c6041840005c10016000059084520011400001081003a0000d0c002c0200a0400244000800101c00007900015012020000082008006105789) else (if k < 23 then 0x900800080fc0001fa0103d0022760450e02201b0002354884624000c10081710442b00045488109c0881280022454004225007a0400e0a001a0802300084581008a10811180811c1200300020581410800040ea040100804140040007105757 else 0x1000c42082f0200b80442c0091a4000298000a080027100194802621000842201f8000780045c3000680005904885a201922001400400f0109300010b08002800109010020400071100140200404a004000010000040080006105715))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x30e8020390140de00a340041c84882f0800b85102b00a0a4800670120944202300008c08022040084000219084751211902006100416200056000144448400088e4002300080b001029021070804141104210000600000061056e3 else 0x8a42f41083b2001e4000394204d81143310a8bc0502dc000ac9802801229400025400090888210002808001f100c710801a02125c840940110491120e0044300000c001828500088020190040400080e0000204000408000061056a7) else (if k < 27 then 0x40c4080300000c02202e2041ac0802a0000a90302700009c04026000098200250004900006300008c208a02044740881b18145c0009604444c440111090382008c8004280000a1000240300726040c040810000044000006105665 else 0xd0020338044c0000308004b90202c4010a80802910049c021250013888205f00007c1011d00126c0015940085c011150121484510e0080341000c2008280010940041c0000720001800006004410404020011000000006105633)) else (if k < 30 then (if k < 29 then 0x4400d8000360000d8811330000cc400324000c5000308108b52002b26029c00027004494080631012800011f8000781001d02106c4021900016008816080054308916020382000d000c2e009080228140040400220900400061055ff else 0x500f80043d0802ec1003a0288dc410b40000d0880328004c00882e0008b44402b4024a1000270800980a12300008e041204808741101b2801600001820015840253004048a00100122342000c8220244040721810c12800061055c7) else (if k < 31 then 0x80fc101bc0022e80003a4020e1548330080c8300300000c06402d4202a808029081498200254030880402108807c0441d10106c2001a01206020017000655400131010450210e41102c2040900a01c0480500880c3020006105587 else 0x2022ce200318800bc0002f0040ba0886a22899440024041088004600000810001f0014760081b1000680001a400064000198104580011520204e020110200400820e0000399000b10802503006040210044020808000000006105547)))))
private def diffWord9 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x1000ec603370020d8084340440c91046e0004b52002b1100a600028060294022230408840042008007c0009e0000781401c00406cc02570080581009408004c2098f00003e6000c20002c88009148018104040000112088006105511 else 0x90cd0008330000cc320300020bc4512b2000a80a0280026940002511408a004200081790001d041268002198440588045300004c040120014400800f1001360300a00012400009802614400041080080004100000500000061054d5) else (if k < 3 then 0x201c0010ae2000b44402b0010a80016840069404823104880000200090780801d0000742001c0112644001800105c240150400500c0120400441488d0000350000c000032120880402182000548000c80002000008840000610549d else 0x1010f40003d0009ec0023a0410e021036a001cc000338005c0000304882b00002c044aa010027084094880a20180810905c008868002194410584021402004c0401208413c4004d08222800809094018000c400040e010400610546b)) else (if k < 6 then (if k < 5 then 0x1d80003640a0cc040719000bc104ac1040a80002a91089a0042400048d280200081781009c40006c3001900295a00015000054001140210482041000203c8044c0820280400900881c0400601001408004200409008000610542c else 0x482b80002e800aac0082a0004a4808278108920002300008c9102008007c0805d2000700001c10006d010192000610001700005d200940208485001040203a4200b000228440080442140010480000c0010208000400200061053f5) else (if k < 7 then 0x40cc000330005c4080304041b40012c0800ac801290a009c02425000190004230240848801f0004780021d0000748021b400464802174000588a4120402410200e04062c0400a0400240000910041c0480590820404000061053c4 else 0x910f00143a0000ea800380104d8080358108c800431000abd0002e8400b18402900829d400250002910402290047c4801d0400710041a00006840617080254884120004440220f4840300240a0a041c4020502040cc020006105390))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x10d8000b52008cc884af0004b88002d0080b08002b8020a44406600a09088022400084020208810740001d20026c0101a80305c45014401048000910200420000f0208350000c10002c2000a1218182000510040c2084006105351 else 0x484c8000714a04b40202c0402a8240280410981002512008c02121200080000200190748049a00006804019008a590005404004c000130201448001000023c8020d04202e0000a0020240100803011410004208104001000610531a) else (if k < 11 then 0x808d0000349400c40086f0c04b00012b0000ac4002a2010a2409240081880106001007c8041d10406c0001b800264080574001542001480004c2401101203c0010e02182d0010920041c000070048140408310020400040061052e5 else 0x1008c90026f4001b40202c0020ae010290001a011026210090190210800800c01e04846c0041a0002640001921205800095001050210120000488001180803c0440d4000308000b005220410062020101010200000809000061052af)) else (if k < 14 then (if k < 13 then 0x6000d8000362804cc908300000c04046d4820a880029210898420a30200890802000407c1081d4081680001aa2405800215000851001120100460848d0008300020b0a00248000802001c1000600001900804208008104000610527b else 0x20ad0002a0000a8000a90002a00002880009c000a60020950102300048804021800080000202042760221a000069200970048540405300004c080120002446000f1100340808b0008280000a102618800054410084020006105243) else (if k < 15 then 0x800d00c2700000c08402e0000b80002e280ca81482710209400025200090001a20200841041f0002780801d4a00686001800006001116084c481081000043c0200e0400340200c10842600407084014402030020082100006105217 else 0x1200bc1002e8080b04002b0000ac5012802009c000a60000984242300008e1211f00007c0049d10046c4001a04006410097021450000149004444001004003e0200d0000342000c1002280420800021c0028511010820800061051e2)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x2bc4802d0212a8012280210980102504048c801210000840015f0110740021c00016c0001b240064000582900540c01300004c200120210402808d0008304000b0200284020800101c004850000140200484100440000061051b1 else 0x4009b4010ab0000ad001290400a20012601848c140600023748001c00106d08019800061020162200500001400804c8481000403c8000e10182c0000b08002900009c0001c020062000148000400800c000030028050000006105181) else (if k < 19 then 0x4088c8000b10001c00202f4420b0000ea1040a140026200094200240000900042300008e5211e0000788021c006068a101700085801414100248004110001402004e0100340004c02102a02107000418040440485000000006105151 else 0x4c02022e1200b00802b0084a4012a64000950002400248804021020080000200000800401f2020740181b00006c425170030540001520024c080124000444004f00003c8004d0800320008a02042010046080110252000610511c)) else (if k < 22 then (if k < 21 then 0xa0a4000a80000a00082700009c0002750049000024044088002a00014780405c00026c0009a020460040170802540121300004c940108422300100b00002c040498801180000600001a0080400200c0000300140480000061050eb else 0x2000c8084af0020b88002d5100a8108280860940002540108c04061000084100201100780421c08006e0081920006042016200056018120000484050f00003d0000e0804304400a002120080861001100420202000420000061050c0) else (if k < 23 then 0x400a4000290000a408028010198014a300a084010201080781021c0012680005920025c400160000592101300004c060110010430080d10812801009000420002070050140080420000c0000304000800002004800000000610508d else 0x280c00082f0000bc0082e0000b90002d0100b00802b0005a4200a7210094084234001860105e0040740001d20106c180580003580019400804d000120220401104d10402c0200a41181800405040010200032000080820006105063))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x21b40002d0020b0202a94000a00042702009800026042090800231010840002140407c1001e0846684001900106010216400250028122000450001000004120c0c00202c41009000c1c0060501010c010020401000000006105031 else 0x4d4800340001ce010311400bca002d0200b08002b0008a809028048194010a30108840411f2000780001e1001700209a10845c001160020550101310a0400200f3004310040a01291800006000114000842004090400006105002) else (if k < 27 then 0x400d8004350400d0020b20000c9000312120ba0042c0800ac0082a2000a480227100494100240620860002010a0748011b0088654001700005c0801684404e1011001003d4220b61101c00806021010008821800000000006104fcc else 0x8000d8008740002ce200318400bc8002e1180ac0002b2008a5042260802922006100a07c8401d0008714001a04206008017001058400150000540101410004c0011284203c0900d04022c1010900481c801050290088400006104f95)) else (if k < 30 then (if k < 29 then 0xd6101320044c02002f0000bc0202e0510ad002290800a021026000494001630900840211f4010760001c04006c0041a0c105c02055088248040110000458250c00202c0040a00122041045008508000810100000000006104f5e else 0x811a8000a90062980002620c08c200a1410a740051b00006e8081840005c2101580104c400510000440001101023c0000f0080380080d00092c0000b8000280000a0001248000800401c48005010012000030200090008006104f29) else (if k < 31 then 0x144b08002b0108a4000290000a41002801009c10026001094000251022880016000017c0011e21026c0401a5000610041605005004212080045000108800380000e0000380408c080829041070080188000504200d1800006104efc else 0x1080b40012c0002ac0402a3000a10022600109500024a010840022080007c1001e0200742901a0040640001910205c201152104482108f00003d0800d0000340010c01002c1020942011800444880008100010004000000006104ecd)))))
private def diffWord10 (k : ℕ) : ℕ := (if k < 13 then (if k < 6 then (if k < 3 then (if k < 1 then 0x2004b00052a0018a01402600019400824402088004210200800801f00007e0081d1420681001910845802114200248000120002440001110043d0000e21102c8000a0020240420706001420004804008000028002000000006104e9e else (if k < 2 then 0x208c04a42c0000b00002c0094a60012700109a0002505008e0402100008418a5c00016d008190000640001988005c00495000250008139080401280d0000340010c00c0280100928401881004000010040034204000000006104e70 else 0x210b42006b0040aa0802888009800026081092000a20042800101f8400744009b00006c1001a1000644001800015c1005500844c0281110203c0110d0004302000b2000280010900402000087100a10040030080090008006104e3e)) else (if k < 4 then 0xbd0022d0021ac0822904019d0002600089404024050088048200021780001e44086c0401a41006100855000054102520408401000f0020391000c0000300800b0021240020840081908004020108008010200000000006104e0f else (if k < 5 then 0x1a020165000094420231002840082000027c0089d8000700101b1000680001a80125c000170040582801408004e000120000490940e0001340000d00003420c0a4a1018000060000180020500280c002020000090800006104de0 else 0x1400d0410320410c0000300210b80806c0820a80806840089800a2404008c10022a018780001e2004720001b009064004180000600001800025d06014400a450420e0048308100a08042080106280010021020040040010006104db7))) else (if k < 9 then (if k < 7 then 0x4000a8440280108988406300c0842081f0804740081c00406c0101a000264000190010610021600215000014440048000128004400210e0000384800c40002c4000a0008248000820001c00007008414228410000041000006104d81 else (if k < 8 then 0x845ac8206800809c00027800098100a408008d200210400800081f0010780041d0000740201c51006400019280458220142080485001010203a0000d0002322000a4020202804540001000203a00004000010004000000006104d56 else 0xb60052a0000a8450a6010190210220802800002080007c2041d40206c0001b00006c0001b0214600a016000058041140804488011004003e0000e0050302000b0800290400804001c140050000144a0021080000000006104d27)) else (if k < 11 then (if k < 10 then 0x100ac0012a0000a80002a0022a020426801090100238000880402140047c0209d20026c8001a000264000988011560081346203c1000ea1002c0000b0200280000a0000288000900202010086821108204000000000000006104cfa else 0xa00012710009800026000098008250020922006108087c0401e00007a0001d0080700001c00206c1009910006008416000855102128000450220e1008300000c08002c0280900002400048400118042040410080210006104cce) else (if k < 12 then 0xe4801370021d4110330200c8000324010c00812e1080b10002b2800a4000a89040940082401088a00021408c750001c080564020180420582045300004d004112000400820e004230a010910021c5100400001120a0006104ca6 else 0x2000b88202c010aa4001671020940142302008a004208010780409c0840680201904025c00017010058040150000544101300004c400120011400080f4018300000c0000308100a208020400070a0014002048004080240006104c6d)))) else (if k < 20 then (if k < 16 then (if k < 14 then 0x101bc0082e0051ac0022a0410a2800261000940006410208a200200a00780001e4008704009a00255c0081608405000213800048002115100382004c00102c0004a0008240400840021844103080008400018000000000006104c3e else (if k < 15 then 0x400090201220000880002204287c0001f1100740001d04026e0001a0400641001800025c00017102252400120220420010e20822c0000b20002810009002020041060008140000500810c0000300000c0000300000d0808006104c0d else 0xbc2882c8004a9400a701458c000238040841401f8080750001c2080680001a802060005160000580001628005250011000044004100000408000f1080340844a040024040084108142000400200c200410000040040006104be8)) else (if k < 18 then (if k < 17 then 0x411a400029a110940402400018c004220808800011f00007ca011c1400680005900006482017004058a001400104d000120080444008f00003c0040e8800300000c020828800090002220800644100c080024000048000006104bb9 else 0x20809404024000092200220004840002100a07c4001e0800740051b1000682201800105c2001601005400015080052000520008440001101403c0280d8000300020b0200280020928811400005400010040030100088010006104b8d) else (if k < 19 then 0x1069c800260001940012400088c011210000840881f00007c4101d20206e1001900006482017400454400930008490001102803c0000f0001380020d0000344010b00002e0044804201882004010108000810800000000006104b66 else 0x40109c8002609018c10022000088001210100804009e0800741001c4040682001900505d00016020250820120040440001122003d4010c00802c0820980041c040060000181004400080c00003004008000020008048000006104b3c))) else (if k < 23 then (if k < 21 then 0x9c8102504108d1082000087c0001f0010792021b00026881018045054002148200484001104403c0800e0204300000c10002c0020a8000240400800201e000060000180000600801420004401008000020002040004006104b13 else (if k < 22 then 0x4400a40002900229c104250010900202308008800a2040007c4101d0080700001c800468010190000640001920045c040550040520001300004d040111041382000da0002c8100914001d00805000a0c000030040080880006104aec else 0xac0082a0800a6802260044901006200008800022000088204204010780101d0000740001d80806c0011a104060040172000580209400104c001120100442288d0000348800b40012450007802810080820041000000006104ac1)) else (if k < 25 then (if k < 24 then 0x2000b00082b0200a88202800049c0142540108c00023202084080208204744101b0010690041800085ca0015020050804121001400140e00003a0208b0080280000a0000290010810001d00805000014008041040080440006104a96 else 0x940002511008c4102141007c0001f0082740001d800070a08580000610001700005c0001700005c002160020542001400024c041110400401440d1000304108902081c0000700001c00806041010040030011041000006104a69) else (if k < 26 then 0x8c020222000842002000107c0011e0001741011b010068004194000610001708a05000213008844000110000448008f2000380000e0000380100d0040300400b00002c4088800081c0820508200c080020008048000006104a44 else 0xa8000540002a000150000a8000540002a000150000a8000540002a000150000a8000540002a000150000a80025101024080300400780003c0005c0208c50064000020000104500520801800408080020100005104a21)))))
private def diffWord (k : ℕ) : ℕ := (if (k/32) < 5 then (if (k/32) < 2 then (if (k/32) < 1 then diffWord0 (k%32) else diffWord1 (k%32)) else (if (k/32) < 3 then diffWord2 (k%32) else (if (k/32) < 4 then diffWord3 (k%32) else diffWord4 (k%32)))) else (if (k/32) < 8 then (if (k/32) < 6 then diffWord5 (k%32) else (if (k/32) < 7 then diffWord6 (k%32) else diffWord7 (k%32))) else (if (k/32) < 9 then diffWord8 (k%32) else (if (k/32) < 10 then diffWord9 (k%32) else diffWord10 (k%32)))))
/-- In each group of sixteen consecutive denominators the bit planes encode
the successive drops in the inclusive prime count. A population count gives
the exact drop from the first denominator of the group. -/
def table (i : ℕ) : ℕ :=
  let k := i-768
  if k < 32768 then
    let g := k/64
    let j := k%64
    let w := errWord (k/512)
    let b := w &&& 15
    (anc g*(64-j)+anc (g+1)*j)/64 + ((w >>> (20+b*(k%512))) % 2^b) - ((w >>> 4) &&& 65535)
  else
    let t := k-32768
    let w := diffWord (t/512)
    let b := (w >>> 20) &&& 15
    let o := (w >>> 24) &&& 15
    let recd := w >>> (32+(16*b+o)*(t/16%32))
    let bits := recd >>> o
    let h := 2^(t%16)
    let d0 := Small.pc16 (bits % h)
    let d1 := if b ≥ 2 then 2*Small.pc16 ((bits >>> 16) % h) else 0
    let d2 := if b ≥ 3 then 4*Small.pc16 ((bits >>> 32) % h) else 0
    (w &&& 1048575) - (recd % 2^o) - d0 - d1 - d2
end OMA.SemiprimeSeven.Medium

namespace OMA.SemiprimeSeven.Medium
open A357741Sieve Wheel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def allStrikes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191]
private def strikeBits : List ℕ → ℕ
  | [] => 0
  | p::ps => 2^p ||| strikeBits ps
private theorem strikeBit_member (l : List ℕ) (p : ℕ) : (strikeBits l).testBit p = true ↔ p ∈ l := by
  induction l with
  | nil => simp [strikeBits]
  | cons x xs ih =>
    simp only [strikeBits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, ih]
    exact or_congr eq_comm Iff.rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem strikeBits_eq : strikeBits allStrikes = sieveW 0 8192 ds % 2^8192 := by decide +kernel
theorem strike_mem {p : ℕ} : p ∈ allStrikes ↔ p < 8192 ∧ p.Prime := by
  rw [← strikeBit_member, strikeBits_eq, Nat.testBit_mod_two_pow]
  by_cases h : p < 8192
  · simpa [h] using testBit_sieveW_ds (lo:=0) (S:=8192) (by decide) p h
  · simp [h]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def cut (i : ℕ) : ℕ := X/i+1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cut_anti {a b : ℕ} (ha : 0<a) (hab : a≤b) : cut b ≤ cut a :=
  Nat.add_le_add_right (Nat.div_le_div_left hab ha) 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def cap (top : ℕ) : ℕ :=
  if top ≤ 512^2 then 512 else if top ≤ 1024^2 then 1024 else
  if top ≤ 2048^2 then 2048 else if top ≤ 4096^2 then 4096 else 8192

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def factors (top : ℕ) : List ℕ := allStrikes.filter (fun p => decide (p < cap top))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem raw_window {u v i : ℕ} (huv : u ≤ v) (hv : v ≤ 8192^2) (hi : i < v-u) :
    (sieveW u (v-u) (factors v)).testBit i = true ↔ (u+i).Prime := by
  have hcap : v ≤ cap v ^ 2 := by unfold cap; split_ifs <;> omega
  have hle : cap v ≤ 8192 := by unfold cap; split_ifs <;> decide
  have mem {p : ℕ} : p ∈ factors v ↔ p ∈ allStrikes ∧ p < cap v := by simp [factors]
  have h2 : ∀ d ∈ factors v, 2 ≤ d := fun d hd => (strike_mem.mp (mem.mp hd).1).2.two_le
  have cover : ∀ p, p.Prime → p*p < v → p ∈ factors v := by
    intro p hp hsq
    have hlt : p < cap v := by
      by_contra! h
      have := Nat.mul_le_mul h h
      rw [pow_two] at hcap
      omega
    exact mem.mpr ⟨strike_mem.mpr ⟨hlt.trans_le hle,hp⟩,hlt⟩
  rw [testBit_sieveW hi _ (fun d hd => by have := h2 d hd; omega),
    sieve_cond_iff_prime (N := v) (by omega) _ cover h2]
end OMA.SemiprimeSeven.Medium

namespace OMA.SemiprimeSeven.Lehmer

theorem skip_gap {a b : ℕ} (hab : a ≤ b)
    (gap : ∀ n, a ≤ n → n < b → ¬n.Prime) (x : ℕ) :
    stage a x = stage b x := by
  ext n
  simp only [mem_stage]
  by_cases hn : 2 ≤ n
  · have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have h : a ≤ n.minFac → b ≤ n.minFac := by
      intro ha
      by_contra! hb
      exact gap _ ha hb hp
    have h' : b ≤ n.minFac → a ≤ n.minFac := hab.trans
    tauto
  · simp [hn]

def base (x : ℕ) : ℕ := if x ≤ 16 then Small.pi x else 6+(Wheel.rough x-1)

theorem base_correct (x : ℕ) : base x = (stage 17 x).card := by
  unfold base
  split_ifs with h
  · rw [Small.pi_correct _ (by omega),stage_finished (by omega)]
  · rw [stage_wheel, Nat.min_eq_right (by omega), Wheel.rough_correct]
    have h6 : Nat.primeCounting 16 = 6 := by decide
    rw [h6]
end OMA.SemiprimeSeven.Lehmer

namespace OMA.SemiprimeSeven.Lehmer
open A357741Sieve

def basePrimes : List ℕ := [2,3,5,7,11,13]

theorem base_members {p : ℕ} : p ∈ basePrimes ↔ p.Prime ∧ p<17 := by
  constructor
  · intro hm
    simp only [basePrimes,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h|h|h|h|h|h <;> subst p <;> decide
  · rintro ⟨hp,hl⟩
    exact (by decide : ∀ n : Fin 17, n.val.Prime → n.val ∈ basePrimes) ⟨p,hl⟩ hp
end OMA.SemiprimeSeven.Lehmer

/-! Sorted prime pairs from the OMA A357741 endpoint proof, following Daniel Zagaynov. -/
namespace A357741Cited

open OMA.S_oeis_a357741

/-- With the factors sorted, the first factor is the least prime divisor. -/
private theorem first_le_of_prime_dvd_product {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≤ q)
    (h : r ∣ p * q) : p ≤ r := by
  rcases hr.dvd_mul.mp h with h | h
  · rcases (Nat.dvd_prime hp).mp h with e | e
    · exact (hr.ne_one e).elim
    · omega
  · rcases (Nat.dvd_prime hq).mp h with e | e
    · exact (hr.ne_one e).elim
    · omega

/-- Count each semiprime at most `x` once, using its ordered pair of prime factors. -/
theorem semiprimeIndex_eq_prime_pair_sum (x : ℕ) :
    semiprimeIndex x =
      ∑ p ∈ (Finset.Icc 2 x.sqrt).filter Nat.Prime,
        ((Finset.Icc p (x / p)).filter Nat.Prime).card := by
  classical
  let P := (Finset.Icc 2 x.sqrt).filter Nat.Prime
  let Q := fun p => (Finset.Icc p (x / p)).filter Nat.Prime
  let pairs : Finset (Σ _ : ℕ, ℕ) := P.sigma Q
  let value : (Σ _ : ℕ, ℕ) → ℕ := fun t => t.1 * t.2
  have mem_pairs (p q : ℕ) : (⟨p, q⟩ : Σ _ : ℕ, ℕ) ∈ pairs ↔
      p.Prime ∧ q.Prime ∧ p ≤ q ∧ p * q ≤ x := by
    simp only [pairs, P, Q, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hp⟩, ⟨⟨hpq, hqmax⟩, hq⟩⟩
      exact ⟨hp, hq, hpq, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hqmax⟩
    · rintro ⟨hp, hq, hpq, hmax⟩
      exact ⟨⟨⟨hp.two_le, Nat.le_sqrt.mpr ((Nat.mul_le_mul_left p hpq).trans hmax)⟩, hp⟩,
        ⟨⟨hpq, (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hmax)⟩, hq⟩⟩
  have image_eq : {n : ℕ | n ≤ x ∧ IsSemiprime n} = ↑(pairs.image value) := by
    ext n
    change (n ≤ x ∧ IsSemiprime n) ↔ n ∈ pairs.image value
    constructor
    · rintro ⟨hn, p, q, hp, hq, rfl⟩
      rcases le_total p q with h | h
      · exact Finset.mem_image.mpr ⟨⟨p,q⟩, (mem_pairs p q).mpr ⟨hp,hq,h,hn⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨⟨q,p⟩,
          (mem_pairs q p).mpr ⟨hq,hp,h,by simpa [mul_comm] using hn⟩, Nat.mul_comm q p⟩
    · intro hn
      obtain ⟨⟨p,q⟩, hmem, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hp,hq,_,hmax⟩ := (mem_pairs p q).mp hmem
      exact ⟨hmax,p,q,hp,hq,rfl⟩
  have inj : Set.InjOn value ↑pairs := by
    rintro ⟨p,q⟩ hx ⟨r,s⟩ hy heq
    obtain ⟨hp,hq,hpq,_⟩ := (mem_pairs p q).mp hx
    obtain ⟨hr,hs,hrs,_⟩ := (mem_pairs r s).mp hy
    change p * q = r * s at heq
    have hpr : p = r := le_antisymm
      (first_le_of_prime_dvd_product hp hq hr hpq (heq ▸ dvd_mul_right r s))
      (first_le_of_prime_dvd_product hr hs hp hrs (heq ▸ dvd_mul_right p q))
    subst r
    obtain rfl := Nat.mul_left_cancel hp.pos heq
    rfl
  rw [semiprimeIndex, image_eq, Set.ncard_coe_finset, Finset.card_image_iff.mpr inj]
  exact Finset.card_sigma P Q

end A357741Cited
namespace OMA.SemiprimeSeven.Anchor
open Medium
open OMA.S_oeis_a357741

theorem prime_interval {p z : ℕ} (hp : p.Prime) (hz : p ≤ z) :
    ((Finset.Icc p z).filter Nat.Prime).card = z.primeCounting - (p-1).primeCounting := by
  have eqs : (Finset.Icc p z).filter Nat.Prime = z.primesLE \ (p-1).primesLE := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_sdiff,Nat.mem_primesLE]
    have := hp.two_le
    grind
  rw [eqs,Finset.card_sdiff_of_subset (Nat.primesLE_mono (by omega)),Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]

theorem pairSum_range (pi : ℕ → ℕ) (a x : ℕ) :
    pairSum pi a x = ∑ p ∈ (Finset.Icc a x.sqrt).filter Nat.Prime, (pi (x/p) - pi (p-1)) := by
  unfold pairSum factorSum
  rw [show Finset.Icc a x.sqrt = Finset.Ico a (x.sqrt+1) by ext n; simp,
    Finset.sum_filter,Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  have hlim : a+i ≤ x.sqrt := by have := Finset.mem_range.mp hi; omega
  have hsq := Nat.le_sqrt.mp hlim
  simp only [pairTerm,hsq,and_true]

theorem original_rank (x : ℕ) : semiprimeIndex x = pairSum Nat.primeCounting 2 x := by
  rw [A357741Cited.semiprimeIndex_eq_prime_pair_sum,pairSum_range]
  apply Finset.sum_congr rfl
  intro p h
  obtain ⟨hbound,hp⟩ := Finset.mem_filter.mp h
  have hsq := Nat.le_sqrt.mp (Finset.mem_Icc.mp hbound).2
  exact prime_interval hp ((Nat.le_div_iff_mul_le hp.pos).mpr hsq)
end OMA.SemiprimeSeven.Anchor

namespace OMA.SemiprimeSeven.Anchor
open Medium A357741Sieve

def piMask := sieveW 0 262144 ds

def compactPi (n : ℕ) : ℕ := Vector.tabPrefix piMask (Vector.packed piMask) (n+1)

theorem compact_correct {n : ℕ} (hn : n < 262144) : compactPi n = n.primeCounting := by
  unfold compactPi
  rw [Vector.tabPrefix_eq _ _ (by omega)]
  change _ = Nat.count Nat.Prime (n+1)
  apply count_congr_lt
  intro i hi
  simpa [piMask] using testBit_sieveW_ds (lo:=0) (S:=262144) (by decide) i (by omega)
end OMA.SemiprimeSeven.Anchor

namespace OMA.SemiprimeSeven.Anchor

structure Span (a N : ℕ) (L : List ℕ) : Prop where
  ordered : L.Pairwise (·<·)
  mem : ∀ p, p ∈ L ↔ p.Prime ∧ a≤p ∧ p≤N

theorem rank_prime_succ {p : ℕ} (hp : p.Prime) : p.primeCounting = (p-1).primeCounting+1 := by
  change Nat.count Nat.Prime (p+1) = Nat.count Nat.Prime (p-1+1)+1
  rw [Nat.count_succ,if_pos hp,show p-1+1=p by have := hp.two_le; omega]

def primeWeight (a y : ℕ) (F : ℕ → ℕ) := ∑ p ∈ (Finset.Icc a y.sqrt).filter Nat.Prime, F p

end OMA.SemiprimeSeven.Anchor

namespace OMA.SemiprimeSeven.Anchor
open Medium A357741Sieve

def bitmapFrom : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, a => if piMask.testBit a then a :: bitmapFrom k (a+1) else bitmapFrom k (a+1)

theorem bitmapFrom_eq (k a : ℕ) :
    bitmapFrom k a = (List.range' a k).filter piMask.testBit := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [bitmapFrom,List.range'_succ, List.filter_cons, ih]

def primeList : List ℕ := allStrikes ++ bitmapFrom 204800 8192

theorem mask_iff (p : ℕ) (hp : p<262144) : piMask.testBit p = true ↔ p.Prime := by
  simpa [piMask] using testBit_sieveW_ds (lo:=0) (S:=262144) (by decide) p hp

theorem large_mem {p : ℕ} :
    p ∈ bitmapFrom 204800 8192 ↔ p.Prime ∧ 8192 ≤ p ∧ p < 212992 := by
  rw [bitmapFrom_eq,List.mem_filter,List.mem_range'_1]
  constructor
  · rintro ⟨⟨hl,hu⟩,bit⟩
    exact ⟨(mask_iff p (by omega)).mp bit,hl,by omega⟩
  · rintro ⟨hp,hl,hu⟩
    exact ⟨⟨hl,by omega⟩,(mask_iff p (by omega)).mpr hp⟩

theorem allStrikes_sorted : allStrikes.Pairwise (·<·) := by
  apply List.isChain_iff_pairwise.mp
  decide +kernel

theorem list_span : Span 2 212991 primeList := by
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨allStrikes_sorted,?_,?_⟩
    · rw [bitmapFrom_eq]
      exact (List.pairwise_lt_range' (s:=8192) (n:=204800) 1 (by decide)).filter _
    · intro p hp q hq
      have h1 := (strike_mem.mp hp).1
      have h2 := (large_mem.mp hq).2.1
      omega
  · intro p
    rw [primeList,List.mem_append,strike_mem,large_mem]
    constructor
    · rintro (⟨hl,hp⟩|⟨hp,hl,hu⟩) <;> exact ⟨hp,hp.two_le,by omega⟩
    · rintro ⟨hp,hl,hu⟩
      by_cases h : p<8192
      · exact .inl ⟨h,hp⟩
      · exact .inr ⟨hp,by omega,by omega⟩
end OMA.SemiprimeSeven.Anchor

namespace OMA.SemiprimeSeven.Indexed
open Anchor Medium Lehmer A357741Sieve

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def w0 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x811f46f1ac691946317c571444d11c451043b0e4330b42909c230741b0541103c0b0240500c010000002 else 0xae2a89c24890230862107e1e0721a0661805c168561283e0f0380d82c0a8240781a0500e030020000089) else (if k < 3 then 0xbe2e8b22b8a62689625090220821f8781d86c1a86016054130461083c0d82e0a02408818048040000139 else 0xd2320c02d8ae2a0a4260962408a218841e86e1b0681885c16854138440f83c0d830098200380c00001fd)) else (if k < 6 then (if k < 5 then 0xd6348ca300b82d0a02709a25888210821f870198641805e150521183c0b82a0881e060100300600002d7 else 0xd8338cc2d8b02a8a227096248902307a1d0721a066170561504a120420f8320b024078180500600003b3) else (if k < 7 then 0xfc3b8e4348ca310be2709625088210821f8781d8701b06a1604e1083c0e8340b82a078160400a0000493 else 0xc02e8b62d0ae2a89c26090230841f87a1d06818054120420f83c0e0360b020068180500c018020000593))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x1003f0fa3d8f0388d2328be2d0a8298a22708a2107e1e070198641604e130480c02e0a824040060000655 else 0xfa3a8e8370d2340cc328be2e0ae280962508a2107c1e0761c86c1905e120460d8340881c0580a0000757) else (if k < 11 then 0xf63c0e2370d8348d0328b42c8a62889c2588e228881e0701b06a16852130480c01e0580c028060000853 else 0x114428fc3c0ec390d4348c62c0aa2a0a2278962307a1805c1584e1083c0e02a0901e0480c02002000094d)) else (if k < 14 then (if k < 13 then 0xca318c02e0b22b8a02408e22884208761b05e16852120460f0360d0300a0220781c06012030040000a63 else 0x120471023c8f0398d2330c82f0b62a8a227890230841e8781705a1504e1283c0c02607818048080000b3f) else (if k < 15 then 0xf43b8de370cc328c02f8b22b8a22809a25890228842086616858150520f0340c028088160480c0000c61 else 0xee388d2330c62f8b82d0ae280962508a1f87c1c86c1a8641805e1504e1083a090220781c060100000d69)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0xfa3d8f43b8ea360d0330be2d0b22b8a0258942087c1e06a1805e160420f0360b82407018048040000e59 else 0x11a440f8398e4380d2330c8318b62a8a428896240801e8781885c168541384a1203c09812038020000f59) else (if k < 19 then 0x1083d8f03a8e6380ce330c02d0ae27092230841e8781b850120420e0360b02a0901a0600e030020001079 else 0x10c3e8f63c0ee370d0310be2d0ae2a0a62809c2688a1e0721b0641504e108400a0240881e0600a0001183)) else (if k < 22 then (if k < 21 then 0xfc3e8f43c0ea390d6348d0318c02e0b22b8ac28096240821d870198480e8360a8280881e070180001297 else 0x12046914411023f0f0360d4348ce2f0b02a09e258922107e1885c15850138420f0380981e04802000139d) else (if k < 23 then 0xfa3d8f03a8d0330c6310b82d0b22809c268941f8781d8721b0601785a1504c118400e81c0600a00014cb else 0x10c419023d8f03a0e2370d2328c62a0a22809c220821e0701b0661604e13048118420f03a0a80a00015cd))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x11a4610e418fa3c0ee390de360ca310c02e8b22809c2208219858130480d02e0781c048100280600016db else 0xec398e0368d8348c8308ba2d0ae2a09e27090218801f8781c8681584e128440f0380d81e0500800017ff) else (if k < 27 then 0x1384b92c4891c4410e420f8398da348c02f0b62d0ae290a22788c21066170541403e0f0260800800018f5 else 0x10c42102400f63d0d6340cc310b42a0a62809a228821f87c1e064168581384c0f03a0881e040060001a2f)) else (if k < 30 then (if k < 29 then 0x1144390a410fc3c8ec3a8e6360d2320b62b898258902107e1985c140420f8320a82406014038060001b41 else 0x1164510a421023f8f63c0ea380d8338cc318c22c0ae2a096218801b856110420c8300981a0600e0001c73) else (if k < 31 then 0x118431003e8f4370d82e8b82d0a826896240821f8761c86c1906013046108300881e04810028040001d95 else 0x126461003e8f43a8e2378dc358ca300ba2b0962408e1f86015052118420f0340a0220400c028060001ebb)))))
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def w1 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x11442106400fc378dc348ca310ba28896240821f87c1e06a1986013046108400d8340a818030040001fe7 else 0x11c4410a410fc3d8f23a8e6378d8320c22d8b42c0a2260962187e1d0601705a1404a108360500e00020ff) else (if k < 3 then 0x11243908418ea3a0e2358cc310c02e89c258821f87c1c0661905e15052118420b82a06010028040002221 else 0x12a4610e431083d0e4388d6340c42f8ba2b8a8280942408a1f0781c8601684e0d82e0901e070100002335)) else (if k < 6 then (if k < 5 then 0x10c3a0e4370d6328c02c8ac2809a25090238781d8721c0661905e1504e1203a0d01e06016048040002467 else 0x1003e8ee3a0e4360d2328be2e8b42a0a62508e228841e076180581384c0f0300a81e070160480c0002581) else (if k < 7 then 0x1304b12446918448fc3d0f03a8e8370d2340ca2d0b2258941c86c1685212046100300a81c0600c0002683 else 0x1224811c42104408e6378c82f0ae2a0a42889824086210781a0661885a1504e128360a8180300800027b9))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x134489144390a410f83d8e4380cc320c22f0b02a0a425890228861f8681804410832098240600e00028df else 0x1324b922481164510a3d8de350ce318c02c0a82789c2007a1b86c198561404e120420e032048080002a1d) else (if k < 11 then 0x1324b12245104408ec390e0368ce308ba2d0a82909e258921e0681505013844108380981a060140002b55 else 0x1404d132489204590e428f6378d2338ba2d8b02a08c228741b05c15850138480f038090200680c0002c93)) else (if k < 14 then (if k < 13 then 0x10c420f43b8e4388d8348c6310be2e0b4298a0268901f0781805a16054138461003a0b828090220002ddf else 0x11e420fc3d0f03a0e2360d6330ca2f8ae298a01f87c1e0701a85213048118400f0240880c018040002f05) else (if k < 15 then 0x1043f8f83c0e0368d4348c62f0b62b8a82889e258902007a1b06817054140480f8320c02c0480e0003029 else 0x1324a924480fc3c0e4378dc340c62f8b42889c2388a1e07019860160460e8340b828090120300a0003139)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x10a410fc3e0f03b0d8348c6300bc2d898228841f87a188601705a120440f8380c02a0780c02006000326f else 0x13c4c126479184490c408ee3a8e4360d6318b82709a250902087e1c86c1504c1083a0b82408804000337f) else (if k < 19 then 0x11e4510c3e8f63d0ee360d2340c6310b82d0b22b8a82989c220781c86a19054138400d8280600a00034c9 else 0x1504b11845112420fa3d0e2378cc328c02f8a02707e1f0721a8641805e13048118420d0220601600035ef)) else (if k < 22 then (if k < 21 then 0x1384b12a4811a4490e419023f0f03b8dc318c02c8ae2b09a2408419864178480e83007018028040003745 else 0x11243106408fc3d0ee3a8dc330be2c8ae2809a25894238721c0541484e120461003a0d8280600a000388f) else (if k < 23 then 0x13a4b926441023f8e0348c6300bc2d0aa2908a210801e06e1b05c150481103e0d826060140300800039a7 else 0xfe3f0f23b0e6378d4348c8308c02e8b62909c2588c1e8741b860150480f83c0d82c07818038060003ae5))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x12649118439023f0ea3a0dc348ca300b2288942407c1d8701985e1684e100340a822070180300a0003bf5 else 0x110429043f8f23c0ea398d42c0aa2889c258902307e1e0721985c16856150500902006014038020003d1f) else (if k < 27 then 0x1464d1324b1264390a42104368d8330bc2d0ae2a0a4258922408c228861b854138440c8300900e0003e33 else 0x15e5013a4d12c49914428f03a8e4380c8318c22d0ae2a0a4278801d06e1b06015850108300500e0003f7d)) else (if k < 30 then (if k < 29 then 0x1404e9284991a45110420ec380de360cc2d09c2608c2187a1805c15854108360c82c0a81a0600c00040df else 0x12c4591444104408fc3b0e4338c02e8b02a0a22487a1d06e198621805a1403e0e0320c020030060004223) else (if k < 31 then 0x118439023f0fa3d0ee3a0e4348cc300b42c8a22689625090228781c066178581484e0f0360d0120004357 else 0x1444e12c4a920430fc3e8f4378d2340c62f8ae2a090238821e076160541183c0e82a0a0220780c0004483)))))
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def w2 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x1063f0fa3d8f03b8d8340c42d0b22a0a6288a02106c1a8641805a1384c0e8300a8280781c0580a00045d9 else 0x12247116420fc3e0e6378da330c02d0a42889e2608c228781b068198541404a1103e0c82a0801400046e5) else (if k < 3 then 0x15e5614a4e9324b1204510e408f83b0e4368c22b8962408c1b862180501384a0f0320981203808000480b else 0x1826016e5a158559444891c46914440fe3c0ea360d4330b62c0a22587a1e0741c8661203e0a806000496d)) else (if k < 6 then (if k < 5 then 0x106400fa3c0ea388de370d8358d2310b82d0ae2b0a61f8701985e148420f0340a81e0600c018040004b07 else 0x1424c9244811a4610c400f63b8e4388d8348be228841f8701a86416052120460f02407812030060004c0f) else (if k < 7 then 0x12c4810e418fa3d8e4378dc348c4300be2c8ac288a0250881f8761c05a160420f0340a8280480c0004d59 else 0x11e469063f0fa3d8f03a8e2370d82f8b42889a2387e1f0701784c118420d82a0a02405810028060004e8b))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x15c5614c5013e4d126469083c8f0390d4320c229098258902187a1b86c150501382c0a820030080004faf else 0x136469124390c421063f0ea3a0d6348c62f8b42b09a25894228821f06c1903c0e8280601602804000510d) else (if k < 11 then 0x1424f93c4791841902400fc378d8340ba298a0258842087e1d86c19860160521383c0b828070060005245 else 0x10e40900388de370d2340c6310ba2c8ac2a0a6228842087e1c06c198641805a1302a0701002806000538f)) else (if k < 14 then (if k < 13 then 0x1444f9304810e421003b8dc340c62f8ba2c8a829894240821f8721905e1504e108400d8280700a00054a9 else 0x1144490e431003d0e22f8ba2a09c26896240821f8781b06a16858130461003c0c0240881c0600a00055f3) else (if k < 15 then 0x16254950529224811c42904408f8390da320c62e8aa2909e2587e1c86c18856150420f01805008000570b else 0x1304a91a431063b8e8378dc358b22b0a825090228821c066190581484e1183c0e8340a01e03004000586f)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x10a3e0f23c0ec390d4338c62d8aa2708a1f8781b8661886017050138441083c0e0320a8200300200059b1 else 0x1565293c4e1364c92a4811e461023d8de340c42d0a6250781d86a16052130460f02e0a828070120005ad3) else (if k < 19 then 0x1184490e408ea3a0e4370d6328be2b8a82889a25090238781685813848118400881e07018028040005c2f else 0xfa3d8ea388de370d8348cc310be2e0ae2889c23888210781c86a1785a150460a81e06016030060005d4f)) else (if k < 22 then (if k < 21 then 0x16e5995c529424f9244810e43106400f0390de370d02e8b229882190601604e120340b81e070120005e57 else 0x17c5a95e531445013a4991a4410a3f8f03b0de338b62a8a427096240841a060150420b018050060005fcf) else (if k < 23 then 0x1404e12e4410a3f8fc3d8ec398d2330c8308b42a89c230781d072180480f83c0d8320901a018020006155 else 0x1505393e4a926460e4388dc358d2330c42d0a8298942087c1c86a19060138421003c0e81202804000629b))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x1324891c42908408ec368d8348bc2d0b02909e258861e06e1805a1504a0f0380c826068140480600063ef else 0x12c479184490c408fa3b8d8348d0330c42d0962287e1d872190601784e108300a0240781c0400a000652f) else (if k < 27 then 0x130491204610e3e8f0390de358d0318be2e0b228894228821c06c190581503a0d8340a828070120006661 else 0x12c4991a449063d0ee370c6300be2e0b22b8ac288a0268942408e2086c1985e1603a0d0220581200067ab)) else (if k < 30 then (if k < 29 then 0x12645904408fe3c8e4380da350d2308b62a0a22408a2106e1a0661884e120360b02a0801e0380c00068e1 else 0x1685795c529344b92c4590e408fc3e0e6390da2f0b6278961e06819862170501283e0f0200480c0006a2b) else (if k < 31 then 0x11e4691443106408fc3e8ee3a0e2378d2340ca318c4300a027096250841c06a1684c1182a0a00a0006b95 else 0x14e4f13045108418fc3e8f03a8de348cc2e0b42b09a258881e0721a8641805e120460d82e090040006cc7)))))
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def w3 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x1665894e5293c4d92646108400fa3d8e4388dc348cc2a0a62207e1f0721a8641805e0b824070120006e17 else 0xf63c8e0350ce330b62c0a4270962307a1d0721b866180541404a1203c0e0320b02006818030020006f83) else (if k < 3 then 0x154529445093c4990e400fc388dc360d6348ca2b09a2387e1e0721985e120400f0340901e028060007087 else 0x12247114439023e0f63b0ea398d2308ba2d0ae27896240861d0621684e110380d8300981a0500e00071e1)) else (if k < 6 then (if k < 5 then 0x1805f16e579504d1324b12043908398da360d22f0b42c09e24886200781d0721504e1283007814000730d else 0x14a4f9364811e4690c419023f0f63c0ee370d0310b2288a0228841b060130461081e070160400c000749b) else (if k < 7 then 0x156529424d9324c11a461063d0f0360cc328b42809a220841f8781a8541484810836090180400a00075eb else 0x1404e9384b92c48916439083c8ea380da2f0ae2a0a427896228841e86e1a06217036098140480e000774b))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x13a4e1344891c46916438fe3f0de350d2320c22d8aa29096240721b066140481103e0a818030020007895 else 0x148511424b12448118340cc328c62f8a825090228842087616052138461003c0e8300a8220780400079d5) else (if k < 11 then 0x1565213e4f11e431063c0ee370d2318c4300be2a09c220841f8761c060130460d02a090100300a0007b2b else 0x14a501344c92c48914411023b0ea360ce320c22e8b42c0ae2a0922407e1e06c1885a1404a060080007c8b)) else (if k < 14 then (if k < 13 then 0x10e421023d8ea348d0310be2d0b22a0942408a220821f8781b05e16858130461084007018048040007de9 else 0x1444a1264891a45110420f2350d2338c82e8b42488c1f8721a06618050120420f8380d81e068180007efb) else (if k < 15 then 0x13c47918449023e8f03b8dc360cc310be2d0a62809a2588a2207c1b06a190541384c0d824028060008041 else 0x1484f9364c914419023f0f0388d0328c6310c02d0b2298a02588a220601203c0d0300a01e0700a000817f)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x11843908418fc3a8e2360c02809a2588e220842087e1c870198641785a1484c0f02e0a8220400600082cf else 0x1745a166589244810e421063e8e4318c02b0a82889a2387c1e066178581483c0e82a0a01c0580400083e9) else (if k < 19 then 0x1364911a449003a8de370d6330be2d0ac2989c268962207e1e0721c06a1504610840090180300a0008563 else 0x1204590e410fc3a8e0368d2330c62d8b428890228861e8781c850128440c82c0a820078120380200086a5)) else (if k < 22 then (if k < 21 then 0x1605715452944509364b1264910c420de330ca2f8b42809a2287c1d87016858150520f0300580400087c7 else 0x14c529404c92e4891c451083d8ec378d2338c8308ae290a22588c2186e1a0540d82a090200600c000892d) else (if k < 23 then 0x17a5e17257156551504d92a4911e4390c360d22708e22084208701b05213048118420f0300b81e0008a85 else 0x1364b11e46102400f63a0de360d22e8a6288a027094238841f8761c064148480f0300b81c0480c0008c0b))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x154541364c9244791a4610e420f6328c42e8a62709a2107e1e0701a85a1484c100360a81e058040008d5b else 0x11842106408fc3e8ee3a0dc348c02e0b42a0a2268942387c1c86c1904e1183a0d82a0881e0580c0008eb1) else (if k < 27 then 0x13e4b9284510a3c0ec390da320c6300b62c09e2607e1e86e1b0661885c1404e108380c8240680c0008fd5 else 0x14e529444c120469083e8ee370d2330ca318b42c8a226896250761c85e150400e82a0a01e0580c0009127)) else (if k < 30 then (if k < 29 then 0x1384d92a469183d8d8318c02f8a227094238841d86a1685813848118420f0300b8240701002806000927d else 0x16e59960569505093e4811a3f0ee378d8340b4298a22809c220841f878130420e8300a01e0581000093c7) else (if k < 31 then 0x1705b968591564b104408fc3e0f6398c02c0aa258842007e1e07419862158501203c09824078120009539 else 0x1184490c408f63c0e4348c62f8ae2709a24088208781d8721a8641504e1303c0e82e090120400a00096c1)))))
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def w4 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x13e4d12c489104390a3e0f2390de360d4338c62f09c260962108019856140440f82a0801e0680c00097eb else 0x1444c1264911e468f43a8e2378ca300b42989c268962387e1f06a190601504c08818058100300a0009931) else (if k < 3 then 0x13e4e1324a122481164510e3e0f0390da348c62d8b02a09e260801e0741b050120440e01e0480c0009a7f else 0x1504f1384b12447914448fc3e8f63a8de360d22e8a22809a220841c06a1985e1303c0d018028060009bc5)) else (if k < 6 then (if k < 5 then 0x16e5a160569484e12c4a9204510c419003f0f0390ca318c43009c2087e1e0700e8340b816028060009d27 else 0x154529444f92648112439023d0f03b8e8370d6348cc300b22889a2588e20864168581501e070120009ea1) else (if k < 7 then 0x128469104390a410fc3c8f0390de368d8320bc2d8b42a89c260781d060168561383e0e0320800c000a001 else 0x15c569545394a4f11e46114409003e8f4390d8330be2d096250881f87c1d85e1604e1182404806000a12f))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x1444d926479184510e418f63a8e8388c4300b82809a2408e1e07019846100340a8220781802804000a291 else 0x11845112418fa3d8f03a8e8378d2300b82688e2207e1f0721804c1204610834090220580c02806000a3db) else (if k < 11 then 0x10e410fc3e0ea390e0378da350cc318c22a8a82909e2608c218781b862170541103c0d82c0a812000a4ff else 0x1344c92848108410fe3c0ea368d2330c22e8b02a8a82909c25890218741b86c138380b02609018000a625)) else (if k < 14 then (if k < 13 then 0x16257150511324a918420fa3c0d6348c6310b8298a0258881f8721b06416854130460c02e02806000a765 else 0x182601765c1645895e5013e49914421023a8e4368cc2f0b42c0ae2a06c18860168440f0300980e000a8d7) else (if k < 15 then 0x1685915e57152529404b116450fe3c0bc2d0b02b8aa2a0a42488c1b0681884e0e030098240500e000aa5d else 0x11a46114439063a8dc360d6328c02e0ac2408e220841f0721986415048108360a8280881e02804000abd3)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x1705a15e571584e9324891443908411023d8ea390e0368d22d0b0240741b86c188541381402006000acf1 else 0x13c4e13249118439063d8f03a0dc330c4300ac28896238821f87c1a85e148400d8340a02402804000ae67) else (if k < 19 then 0x16e5995c569505093e4d92448114418e2370d2340be2a0a62809c258941c06a168520a8240400c000afab else 0x16457950531464f92c48910408f83d8e4360d4320c02d8a22709623062170561203e0c02405002000b11d)) else (if k < 22 then (if k < 21 then 0x1805b962561565013a46910420fc3d8f23b0ba2d0a2270922187e1e0741c86e1203c0e0320b01e000b28b else 0x1625715a4f93248102400f43a8d8358d02e8b42c8a8240881f86a1785a1604e0f0360c02802806000b40d) else (if k < 23 then 0x1324b128451103f0f03b0e6390d4318c02f0b62a0962308a1e8741b0621203c0e0300981a05006000b573 else 0x1765c1685895e559444f9224811a440f8390e02f0a4258841e06c1885c1503e0f0320c02a09802000b6b1))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x162579584e12647110439043c8f03a8d8338cc300aa2889c25892230841e8681684a0f02a03802000b82b else 0x12c4891c4410e3b0ea398d2338cc308c02b898258922107a1d066170541283e0e0240681403806000b993) else (if k < 27 then 0x1725895c509384d92c4690e420f0370d6340ac2a0a02688e228821f06c1985e1203c0c0220700a000bac1 else 0x154541364c12c4992447914418fa388de370d2310b82989a2587e1f070178541203c0d02202806000bc3b)) else (if k < 30 then (if k < 29 then 0x1444e9224811c4510a3f8f83d8ea390e0368c8318922408c200741c85a1584e0f0380981e02006000bd95 else 0x14e4f9384d92a46108419023e8f4378d2318b82c8ae2b0a025890210821c85e16030078180300a000bedb) else (if k < 31 then 0x14a5112c46916421043f0ea398da350d2308c02a8a82908c218841b0621404e0f8360600c02002000c02f else 0x1424e12c491184510e409003f0e2360d2340c42d0a62588a220841b06618052120420701204006000c17b)))))
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def w5 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x12046914411023f0f83c0e6378d8338c62d8b42c0a2260962007a1e05612044108380c83005006000c2cf else 0x16e5a95e541465011c469083d8f03a8d2338c82e8b62909c26090218721b860158540d8320b01e000c401) else (if k < 3 then 0x17c5d968561565113e4d12c4891c440f0390e0368cc300ae278861e8661884e0c82c0a82608002000c575 else 0x150531384c92248116428fc3e0f63c8da338c82e8b62d09e1e06e1b060170500c82a0981404806000c707)) else (if k < 6 then (if k < 5 then 0x11e4490e400f43a0d6348cc310b42b8ac2989a238842087c1e0721c06a1904c0d82a0a02408816000c86b else 0x13a4d12c49910439043f8f0398e4368cc318bc2a8a82587a1e072170541404a0f0300982003808000c98f) else (if k < 7 then 0x152529445013449910410fe3f0f83a8e0368c6300ae2608c228801e862170500f8300b02a0500c000cad9 else 0x17a57956549404992246916441083f8fc3c0e4378d4320a8290901986216850128480801803002000cc41))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x1464d12c4992247116420f6398e4360d2338bc2e8a42408c2186e180541283c0d8300982406012000cdc1 else 0x144501324a1164510a420ec398e4318c22e8aa2a09e248901f8721b862168561504a108300b00e000cf0b) else (if k < 11 then 0x154521304b11e4611443908409003d0f03b8d8318c42b89a2587e19058150420e8360c01c06006000d069 else 0x1524e9384b926481043f0f0390e0368c8318c02f0b62889e258841e072170541384a0f02005012000d1c3)) else (if k < 14 then (if k < 13 then 0x16c5a162581485093e4e12a46912439063d0ee390dc328a8240841d8721985a150480d02a0880a000d321 else 0x12e49922410fe3e0e4350d2330c62d8a42889e2408c2007a1e066188541404e128320781804802000d493) else (if k < 15 then 0x1785815a5394a511424991a449003f0f63a0de358c02f8b4268962387c1a8661203c0d02e0a018000d5c7 else 0x17a5a15c5314a4b922441083c8ea398e4380de330b62588c218781b86c1a0621703e0d82604808000d745)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x13c4e1324a924479063a0dc360d2310be2d0ac298a22808a210821e0761b0661604e0b8280700a000d8cd else 0x1384c126469184490c418ea378dc2f8b82c8a8250821c8701b06615052138460d01e0601202804000da0b) else (if k < 19 then 0x154529485113e4c1264811a430fc3d0ea390dc348b8288961e0761c864168580f03a0c01e05812000db55 else 0x1344c91a45910428f63b0e6350d2320ba2d0aa2889e210801b8621805a1102a0801e0681202002000dcb5)) else (if k < 22 then (if k < 21 then 0x1324991c45108410f63a8e4380ba2d0b02a8962408a200741b86c18860150501383c0b01e03808000dded else 0x1464a11a429023f0f23b0da360c8318aa270982308a200781b85c168480f83c0c02a0801203008000df2b) else (if k < 23 then 0x146511404e9324710e421043f0f63c8e6378d4320ba2d8ae2a8861f8781a05c1683e0f02406814000e07b else 0x15c561464d1324a10e421023f8f63c0e4380d22f0ae2a890230781c8621804e0e0320b02406806000e1cb))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x12c4a92047912421023e8f03b8e2360d6348b82a0a027076168541384c1003a0d82e0a02404810000e329 else 0x1a86919c589384d92647918421003e8ea378d8348ca2e0b4268881f87c19860168481083c08804000e46d) else (if k < 27 then 0x114410fc3c8ea360d4338c82e8b02a8a2270922407a1d0721a066168541203c0e0240780e01802000e61b else 0x12c45112439003e8f63d0de370d2328c42f8b42b0a22809a240881504c1082e0a824060160300a000e73d)) else (if k < 30 then (if k < 29 then 0x1625112c4811a439063d0ee3a8dc358c62f8b8288a026896238781d8701b0661203a0d03007804000e875 else 0x17456152529224811a439043f8f8390e0378d4348cc318a227896228861e0661704e120320a808000e9e7) else (if k < 31 then 0x17c5d96e5a162579585311a439083f0f03b0c8300ba2a89c2307e1d060158501283c0902003802000eb61 else 0x1324a122451104390a3f8fc3c8f0378d42b8a4248841f8741c86e16856140480e02a0800e03002000ece7)))))
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def w6 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x1a4689926317e5e9745c950529424b124439063e8d0300be2d0a82808a2086016852118420b828000ee21 else 0x11c4590e420fe3e0f03a8e4380d2338c82d09e270962408c1d06c1a05a15050110420f02603806000efdb) else (if k < 3 then 0x1705895e561504e9344b1204711645108408f6398e0338b02a09e230861d06e138360c01a0500e000f107 else 0x1886097a559505012e4390a3d8f2398de368d830098228841f8781b86c1683e0f0380c83009812000f281)) else (if k < 6 then (if k < 5 then 0x15e559444e92847114428fe3d8e0348ce2d8b02889c2588c1f8781c868158480f8380781805006000f40d else 0x1685715a5212a46114418fc3d8e4378d8340b42c88a22084208781d8581384c118340b8160480a000f583) else (if k < 7 then 0x12447918408fc3d8e8388de328c62d0b22a09c258942207e1e0701a8601684c120460e82809006000f709 else 0x10c419023f0f03a0dc328c42e8b22a0a227096250821f8761b06a1604c118420f03a0c02e09012000f835))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x1906296e5b15c5394a5212c4790c408f43c0d6348c42f8b82b89a1f86a16854138280881e04810000f94f else 0x18c6197e5e9725a15c569505091a431023f0de370d0328ac2a0962386618058120460d0300a006000fae7) else (if k < 11 then 0x18a5e9725b1504f930499204790c408f63d0ee370d82e0b228096250821c8541303c0b8220781c000fc79 else 0x1485112a49918421023c0ee390d22e0ae268962408e228761c0641785a148481183c0a82206004000fe05)) else (if k < 14 then (if k < 13 then 0x1324791845106408f63b8e4360d2340c02e8b42b0a8298962507e1b04e130420d0300a8240580a000ff5b else 0x1564c92849914439083c8f03a8d4308b42909c260962408c1e8661684a0b02a0801e068140380c0010097) else (if k < 15 then 0x18a5e16e5695454144509364c92c421003a8ca2e09a238882107c19048118420d02e0881e0280400101f5 else 0x1564e92e4b12247110420fc3e0ea330c22d0a8260902287a1e068170541404a0f0320a812038080010391)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x156531444c91a45108410fc3d8ec380ce2d0b028898258922187e1e85c15850108380d82c0600c00104ed else 0x1384c9244811e4610e431023e8e4340ca318a625084208781a85a1384c120460c02e0a01c0400c0010645) else (if k < 19 then 0x1324b11e4691844908400f63a0de328ae2688e2087c1c0661905a148460f0360b82205810030040010795 else 0x160511424d92a4690e420fc3a8cc318be2c8ac2a09a258902388a1c0661784e100360a01e0480c00108cd)) else (if k < 22 then (if k < 21 then 0x188601765a162561565414a5192e4b128488fc3c8e0330b6290862107217050120420f83c0600e0010a33 else 0x16859162571525414045914438f83a8e4380ce320c22e8aa2a09c2408c1f8741805a11036098180010bbf) else (if k < 23 then 0x1625795c5494a51138499204711a3f8f23c0ea368d2320a4278981e8781b866170540d826048080010d2d else 0x18c6017a5b15c55136460f4388ba2e0b42c8a82809a258901f8761c85a1604c118420e81c060040010ec1))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x156529444e92e4691042908410fe378cc308c02b8a22307a1e06e1805c168541202a0781a060020011069 else 0x12646918448fc390de358d2318be2b0962388a2087c1b066190541484e1003a0a828060160480c00111d3) else (if k < 27 then 0x15a529324991e420f43c0ea360cc318c42e0a6280962507e1c86a1504e108400e8240881c040060011317 else 0x1324a91e451003c0e4360d6340c6310ba2b8a82989a22888208761b06017854118420f03a0a00a001147f)) else (if k < 30 then (if k < 29 then 0x1244610e430f43c0ea390de370d6348d0318ae2a0902388a208761c85a120340c02a0881c0600a00115cf else 0x16c571484c92c4a92647918408fa3a8dc2e0b427096228881f072168461083c0e828078180400600116f5) else (if k < 31 then 0x12c4811c421023f8f2398d2330c6308b62b89e26090200781b8621705a138480f0360c02005012001186d else 0x1785c9545292448114418fa3d8de360c42e8b42c8a22808a22084208781484e130460c0120300a001199b)))))
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def w7 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x162571484a92643908408fa3b8e8370d2330ca300b42c8ae268942406c16852138400881c0600c0011b15 else 0x11a4490c418e8370cc328b82d0b22809a2588a1d8721905e1684e120400d0300a822078180300a0011c9b) else (if k < 3 then 0x1865f1745b95c559504b92848916440fc3c0ec338c62f0b62d0aa258922007a1b8601383e0e0080011ddd else 0x1645113a4b12647114429083c0ec320bc2b8a82408a1f8741b8621805a1103c0d81e06818038060011f6f)) else (if k < 6 then (if k < 5 then 0x1585413a4811442904408fe3d8ea380da360ce320bc2789c258862006c1a0541384a0e01e0480800120d7 else 0x13e4f130499184490c408ee3a8e4360d6310b22809c2507e1e07616858150461003c07818048040012235) else (if k < 7 then 0x13e4d9324b1184490c420fa3d8ee3a8dc340cc318ae27094228881f06c1a8601785a1504c1001e001237f else 0x1845e9725b15c5293e4d9264610c421023f0fa3a8de348d0328be2b8961f0781484e1183a0d83400124cf))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x14a519324b1204510a42102398e0368cc320bc2e8b42b8a8278961f854138360c830098240600e0012659 else 0x15e5593a4e1344b92c49922458fc3e0f2380c22d0a4240841b0681885c1504e0d82a080140480e00127a9) else (if k < 11 then 0x16a56156511344b122481083f8e0348cc2d8b42b8aa290982188015050138440c82c0601403002001292f else 0x1645493e4e93449922438fe3a8d8348cc2f0ba2a090230861d0621404e128380c02c07818048080012aaf)) else (if k < 14 then (if k < 13 then 0x1745a956549444e134441083f0f0368d4320c22f0ae28886210781c85a1504e0d82c0a812020020012c1d else 0x1344b1284591442908408ea368ce330aa2909c2488a2187e1b868138420e0360c8300901e068180012d9d) else (if k < 15 then 0x112439003d8ea370d8330c4300ba2e0ac288a0268841e0721785a150400f02e0a82407818058100012ed7 else 0x17c5e96e5a16257958519444d120428f63b0e4368cc308ba2a8a42708a1e074158500d8320901a0012ff5)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x17c5d9705b95e549504e9344c92647114420ec3a8e0318a42408a1c86c1a0621404a0e0260781a001317b else 0x18057150519344b1284991c421043d8e6360d2330c6308bc2e890200781c8681883c0e0320780e0013301) else (if k < 19 then 0x172599625514a509304b126461063f0fa378d6340ca2d0ae2b0a82809a2107c1b0541003c0d00a0013483 else 0x1505394a4e12c4511243908400fc3d0e8378cc328c02d0ae2207c1784c118420d82a0a0240580a00135fd)) else (if k < 22 then (if k < 21 then 0x162559444b92c4891a4510e3d8f2348ce330c02c0aa29096248902107e1e0741c868140480f0020013751 else 0x1504f12a49114439023d8ee360d0328c02d0a8288a02588a220781a866180521384c118280900600138c7) else (if k < 23 then 0x14c5013e4d11c441023f8fc3e0f23c0e4378c8318c02d8ae2a88a2006c188540f83c0b02a050120013a2d else 0x1264410e429083f8f63c8f03b0e0350ba2c09c260922308621078158480e0360a8200680c018020013b89))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x16a5614c511284991a45110428fe398de360ce330a2270921f87a1e06818056140360a818050060013cb5 else 0x1564f1384c1244610e3e8f63d0e8370d6348c02f8b42b0a2268701a8661805e1684c1183c0d0060013e31) else (if k < 27 then 0x150511424e1003e8ea378dc358cc310c02f8ba2709a258881f8781c87019854148420d024078160013f99 else 0x14a511404d1324b126408e6380d2318bc2e8b02408a1d0681884e128440f0380d82c0781a0500800140f3)) else (if k < 30 then (if k < 29 then 0x1524e9384b1264811a42104408e6390e0378c827898218781c86e1985c120440f83c0c820078080014243 else 0x18c609805f1765d1685914a4890e3f8f63c8e6380d8350c82c0a22709621874170420e02c0a824001439f) else (if k < 31 then 0x1605514e509324c12c460f0370d6328c02e8b42b8a6280962408e2107e19054148360a8100300a0014539 else 0x190629725b9605093c4c12647912400fc3c0e2360c42b8a0270901e066190541202e090180580400146a1)))))
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def w8 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x1565292e4b1104390a410fc360c8300b62c0ae2909824086210741805a150501282a0500e03006001484f else 0x148509364c92c4690c419023c0ee318a82808e210821d8701b05a130481083a0d02e0a01e0400a00149a7) else (if k < 3 then 0x1745a9685915e5293e4c92848916410f83d8ec398d82f0b62308a2007e180501383e0e01e050060014afb else 0x168561565494a5013e4b910410fe3f0e0378cc308bc2588a218801e0721a05c168540c8260600c0014c75)) else (if k < 6 then (if k < 5 then 0x15e561565314a4c926420f6398e0360cc2d8b42b89c2608c218841e0721b85a1503e0b0240781a0014def else 0x1906316e59962551505213e4b126481124390c3c0ea388ba2e0ae2a09c2505a160420f02e028040014f53) else (if k < 7 then 0x1224711a410fc3c8e4368d4330c02b8a42588c2107a1e06c1a0661704a0f8300b02a098140380800150e9 else 0x198639865e9705b96a4d12c4a122469143f0de348ce300b62a09e2588420074110420981a0480c0015221))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x1565414c4f9384b12845110438f23c0e6338c8318aa2a0982308a1f87a1985a1103c0e0200780c00153c5 else 0x1384c93049924479143f0fa3d8de370d8348cc328ba2d0ae2b09a240881a86016854118420b8160015529) else (if k < 11 then 0x14a501324b92248110410f63c0d8348ce318b62888c2107e1e86014048110320c01e06814030080015677 else 0x1ea751d2731a869198629785414e5113e4a91e409003b8ea370d02b8a61f8721684c108220400400157c3)) else (if k < 14 then (if k < 13 then 0x16a589585013e4e9384d12e4b126489103e0f2398de2d8a8290a2278982406e1b05c168300600e00159b3 else 0x156541424790e400fc3d8f03a8dc360cc328be2e0ae26896238882087e19854118340901e040060015b23) else (if k < 15 then 0x15c5013a4d1324b120459083d8ec398da330c82e8b42b8a8278961d068168500f0380c0180480e0015c7d else 0x150539484c11e4510e409003d8ea370d8330c42f87e1d86c1a8601785a118400c02809022070040015ddb)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x1224811a459083f8f0368d4318b4290a2278962407a1c86e1b0661885c1404a110360c81e038080015f35 else 0x17c5614a51944501344a1164390a3b0ea330c8318c22c0aa2a09c2586e1584e1103c0b0240600e001605b) else (if k < 19 then 0x17a5d15c5313e4e1344b920420f83c8ea380de330c22f0962106e1a0621404e0f0300a8200501200161e7 else 0x1565013a4d12e49908410fe3e0f0348cc308ae2a8a4288982588c228841b86c1705a0b01e05008001636d)) else (if k < 22 then (if k < 21 then 0x16e5615051132441083f8e0360d2338cc2b8a2248841f8601705a158420e02c0781a0500e0180200164e7 else 0x1665894a5112a48118400fa3d0d8358d0330c62f8ba2a09c1e072160541183c0e8360c01c048040016669) else (if k < 23 then 0x1264691843108419023e8f43b8ea390d6318c02c8962107c1d8721b066190541183c0e8360881800167d7 else 0x14e4f9304a92046112421063f0fa3b8e4378dc340cc2b8a22589422884160541183c0c02a0a00c0016903))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x150521424f12a4911e3c0e8388c6310be2d0a62808a2106a19864180581183c0c0280781c048060016a59 else 0x1685113c4c1184490c3a8e2370d8330b82d0b22809a25894228881f8601504c108300901e0700a0016baf) else (if k < 27 then 0x198621745714c529344711a410f0380de3309e258801e866150501384a0c82c060120380c020020016d27 else 0x14a4f93846108418e8390de370d22f8ae2a0a0240781d86c1785a1484e0f0340c02206016030040016ec1)) else (if k < 30 then (if k < 29 then 0x14a4f93a4e12e4b11c3f8f83a8da350d2330c6300aa2a0961e8781c8661885c1404e0f82c080180017015 else 0x17456956521384811e46114419023e8e8390dc360d22e8a6288942107e168580f0340a8240580c0017161) else (if k < 31 then 0x1384d1224711a439083f8f23c0e4330c22d8a2278982408c228861e872138480f0360c82c0300200172e5 else 0x1505293a4b92646910421043c0d8350cc320c22c0ae28898248861f874198480f0320b014030060017423)))))
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def w9 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x154529384c92c49912421003f0f0328c42e8b82b8ac2989c208781c86a190601685408810030040017581 else 0x1745c96c5394a509364c12c44908418fc3c0de370d0318be2c88a1e064178540e8360a81e0700c00176d7) else (if k < 3 then 0x1926418a5b9685394a51132420fc3e8f4370d82f8b42809c2588e2107c1e0721a85e148400a0100017851 else 0x1625314448910408fe3f0f83c0e6380d2330b62889e2406c198621384a120320c026078140380800179ed)) else (if k < 6 then (if k < 5 then 0x1805f95a55950511384c91843908419003f0fa348ba2e0a62387c1c8601183c0d8340a8280880a0017b5d else 0x1685795c549505314a4f92e4591442904368c82c0a22308a1986218048110420f0320a8260900c0017ce7) else (if k < 7 then 0x1b6691a26197a5d15c5594e5212c420fa3d0de328b22a0a2228842086c17858148400d0300a0040017e57 else 0x1565013e4c92c450fc3c8f0378d4318ba2a89e26092228841e86c1885a15844108380c01a018020018011))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x1444e1264711643904408f23c0e6390e0368cc320c62d0a82308a2106e1a0440f83c0c02c0a814001816d else 0x1705795c4f92245904408fc3c8ea380c02d8ae2588c22886210781b86816854140360a8180480e00182b7) else (if k < 11 then 0x15c559525413e4d128489103f0f03b0d2338c8300bc2d09e270981f874188440f0260781a05006001842b else 0x1845f95c541485092a4690e430fa3c0d0328ba2d0a027096228761c06c19860160481082e0a00c0018589)) else (if k < 14 then (if k < 13 then 0x16c589545293e4811a44908418fa3a8e8390d6330b82a0a22588e2286c1504e1003c0d828060160018721 else 0x1965815a521424d92c4a91e430f63c0e8328c6300ac2a0941e0701b05a0e8300b824058120400a0018895) else (if k < 15 then 0x1344a1264891c439043e0f63b0e4338cc320c6308b02a096228721b0601584a1102c078180480e0018a31 else 0x1324990e42908410f63b0ea378d8348c82d8a226090210741b86017050128420e01a0500e030060018b93)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x15c551504d92a4912046902400fc388d8340be2a0a62809c2388a1e070190521203c0b81e058120018ccd else 0x1264891642104408fc3c8de348c82d8a8290a22308a2107a1e068170541404a0f83c0c026060120018e33) else (if k < 19 then 0x160569424f9364c92a4911a41902400f0370d2310c02a0a62707e1d8601604c0f03a0d0120300a0018f61 else 0x1b46418a5e16856944509324c112439083f0ea378cc2f8ba2889c2685e120461083c0b8280900400190cf)) else (if k < 22 then (if k < 21 then 0x198649765d16857958559524d12c4710e408f23c0bc2d8a8218801e85c128320b02a0981e050120019289 else 0x18c5d1725b9565514a4f12a3f0e8390d8348c62e8b42b094238781c06a19860168521383a0a00c001942f) else (if k < 23 then 0x1264891c44104408ea398e0368c8318aa2909e240841e0721b0681985c168501384a0f81e0600e00195d1 else 0x1745895855950529404c91c4410a420fc348c02e8b02b8a2230781d0681985a1404a0902006818001970f))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x13e4a91e45102400ee3a8d2340c42e8b42a0a6258882087c1d8721b06416858150420e82e078040019891 else 0x19e659925a16056950539424e1364991a400fa388dc2f8b4268781c86a19852118360a8240781000199d5) else (if k < 27 then 0x14a4f1384691443908388dc330c4300be2d0ac298a2268821c064118400f0340a82407818058040019b79 else 0x1ae679685995a551444d9304a9264610e400f03a8e2348c62f89c24060178581383c0d81c0480a0019cc9)) else (if k < 30 then (if k < 29 then 0x12e4811a421023f8f83c0de350d2318c22f0b62a8a8290982186e1b06818850138480d8140380c0019e7d else 0x1505394a509364c11e46914420fc3d8f43c0e8370d2330ca2b87e1f0781c85411824088180400a0019fb1) else (if k < 31 then 0x1565514a4f9384d92a49912418ea370cc328c62f8b228894240761c06c19864178400a81c06016001a107 else 0x1e4781ce6f186611625714e52942408ee3a0e4370cc2f8a0268962107c1b05a1484e1003404804001a26f)))))
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def w10 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x16a5594c4f93a4992044108408f83a8e6390da2d8a829098228841b86c1a05a1504e0f8260800c001a459 else 0x1384d1324891a428fc3c8ec398de350d2338c62d09e258922007e1b0621403c0e02a0801e06812001a5cd) else (if k < 3 then 0x1aa661965e15c559505291e439003f0f03a0e4360ca318c4288a02708a1e0701904e1303a0b82a001a70d else 0x12a449063f0e8390de370d2340cc2f8b82c8a8268942408e228821f058148400f0360d01e0580c001a8c3)) else (if k < 6 then (if k < 5 then 0x1565494a4f93a4d11a441083f8f8398da330b4288982587a1e06e1885c168541203e0d8300600e001a9f9 else 0x18858958511404510a420f2380de350c8300ba2d8aa258902307a1e06e1504a120380d82c0901a001ab55) else (if k < 7 then 0x17054146489144390a408f6398e0308a8258901f8781b8681885a140420e0360c830098240680e001ace1 else 0x1826017c5d968579585013e4d12849914408fe3e0ec2c09c2308a2006c1885a1584e110360c826001ae67))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x15e57158541464d132489143e0f63c0ea330c62d0b02789c2286c1384a110380c8240781803808001afed else 0x17656156541464b92c4891c42104378d8320c2300b62c0a41f87a1d0681983e0c82a0601403006001b14f) else (if k < 11 then 0x17c5795654144501324991a45108410de360cc300b42c0ae2a8961f87a1c86e170380781805006001b2d5 else 0x15a551364a914400fc3b8e8390c6300ac25894238881f8701b06a1904e1183c0e8340b81e0300a001b469)) else (if k < 14 then (if k < 13 then 0x1244610e43106408ea390de370d2300b82d0b22b0a826890228821c05e150460f0340a82207012001b5c5 else 0x1e0751bc6d1a86618c6297a521444b126461023c0ee388dc358d2340c42d09022876180420a022001b6eb) else (if k < 15 then 0x12047110421023f0ea398e0378cc300b62d0a8290a227898228781b05c140440f83c0d8320a812001b8db else 0x16c5815c5513e4c120430ea3a0de358d2340c02d0b2228821504e1003c0a01c060160480c02804001b9fd)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x19a631805d16e5a9624c92c46910410f63c8f0380de350c22e8b62d0921e06e158540d81e05002001bb81 else 0x156511404e12e44108410f63c8f03b0d2330c82e89c2107e1e0741b8561504a0e02c0801a03006001bd25) else (if k < 19 then 0x17c5e9705a15e571525314a4c92e489204690a410f23b0b62c0a82889c2306c180420f02004808001be87 else 0x1825b962571584d1324b120471043f8e4320bc2c0aa248861e07218056150440f0380c02c0901e001c019)) else (if k < 22 then (if k < 21 then 0x162581564e130468f63d0e2370d6348cc328c02e8b82888e210781a85e150420b8240881002806001c1ad else 0x1384d1264711a4591043908408fc3c8ea390c22d0a42788a210721a0661885a1203e0d8300600e001c32b) else (if k < 23 then 0x1504f9344891c45914428e0368cc2e8a42789c2306e1b050138440f0380d832098240781a03808001c46f else 0x1725b96c551444f130499184510e400f4370d6330c02e0ae2887e1c06a1985a13048088180580a001c5c7))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x19e62986611805d16c559484d92648118421023f0fa340ca300b42a0962508e1f076190360a00a001c73b else 0x168571424d92c4911a461083e8f43a8e8340cc2b8a82809623870178541484e1003a0881e0580a001c8df) else (if k < 27 then 0x1765d15e561565293a489203e0f23a8d4348c82f0b62b8aa2a0721b066188540f02c0a82006002001ca51 else 0x144469184390c420fa390d0328be2d0ae2b0a8238842087c198641604e118400d8300a8160480c001cbcd)) else (if k < 30 then (if k < 29 then 0x1825d9745a95e5414c51132410f03b0de360d4348b62c0ae260862107e1b85a0e02c0601403806001cd15 else 0x1865d172599485093e4d92046106408fc3d0f03a0cc300be2b8a02688e1e072190400a82207018001ce9d) else (if k < 31 then 0x160571565212c4a9144390c409003f0ee388d8340ca3108e220641805213048118420f02a0780c001d02f else 0x1b46a9a46417a5d16e5a166559424e12a400ee390e2318ac2a0821e06c1a8661904c0d02e0a824001d197)))))
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def w11 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x1404a122481023e0ec368d8338c6308b42c0a42588c2287e1c86816844108380d82c0981a06014001d351 else 0x1645414a5013a4710e410f63b0e6368cc320c22788c218801d0721a0561504e0d8300781404808001d49b) else (if k < 3 then 0x17e5e9685995a5514a4f13649120451003d8ee3a0e2370d02d0ac2386418052118420f0340a012001d60b else 0x1244791845100388de370d8340c6310ba2c8a827096238821f8701b0661805a0e82e0a81c04810001d791)) else (if k < 6 then (if k < 5 then 0x15e571525314a5113a4d12e49922441083f0f83c0d22a8a226096228841e0680f8300b02a05002001d8bb else 0x1565313e4d11a408fe3f0f2398e4350c8318c02d0ae2a098240801e8721b05a128440f83c0a818001da23) else (if k < 7 then 0x1865d162559465113a4e1324b92c4991c4390a3c0ec380de348cc308b62889c2307e1d03e0f024001db7f else 0x15a551424f9384390c41902400e8360c4300be2a0942388821078190581384c120460a82404810001dd13))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x1745a15e561525292c48110420fe3f0e6350cc2b8a42887a1e06e1b05a120440b0260500e03008001de79 else 0x1885d16a57956541444b914410fe3d8e0360d2300b629096230861a060168561203e0d81805002001dff3) else (if k < 11 then 0x14c5113a4e11c46916408f83a8e6380de348bc2d0aa2909e2588a210801b86c1a0480d82a09814001e185 else 0x1685894e509384c124430f43a8d6348ca318b82b0a8228761c8701b064160520e8300a8220480c001e2e3)) else (if k < 14 then (if k < 13 then 0x16859162519404f93a4d126429083e0e6360d2320c62f0aa2909c2588c228721a0540981203806001e44f else 0x1865d1705895e5614a511404991c3f0e4368d4308c02d0a42408c2007a1b862150501381203802001e5bd) else (if k < 15 then 0x16c5a162571544d92c451083e8ee3a8e4388c62989c268901905e118420b8280781c0601204006001e751 else 0x17a5814e509364c1204610c420fc3a8dc348c02e0b42a0962387c1c066190581484e1001e0580c001e8bf)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x1644e9324a11c4690e3d8ec398e0348cc320ba2d0b02889824086210781c86e168540b02005002001ea43 else 0x154541444e11e421003d0f0370d2300b42809a25890220841f87c1c84c120360b82a0a0220300a001ebbf) else (if k < 19 then 0x17e5d1625093e4e12043908419023f0f43a0e4358cc300a8208781c06c178581484e0a81c03004001ed15 else 0x1a8691a25e16257150529364b0f63d0ee388d6348a825090228821f8781a8641684e1182807012001ee95)) else (if k < 22 then (if k < 21 then 0x18c5d160571424e1244610e3e8f63c0ee388dc348c6310be2a0a62708a1c06a16052120340781c001f04b else 0x1264791844908409003e8ee390e2360d2330c42f8b82709a25090228821f8601604c0d8280881c001f1dd) else (if k < 23 then 0x1aa6698c619805915e571504891c439023a8d8348bc2a09e258721b868180561404a0e0360b012001f313 else 0x120469144410a410f83b0e6350d2318c02f0b0258922308a1f8781b85a158480e0260901403002001f4c9))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x1725b16057148511424d930408fc3c0ee340b82b8a82809a258941e0701785a148360a8280300a001f5fd else 0x1404f932499224710a380da360d2308ba2d09e248861e06c1885a1505013844108380c02609014001f787) else (if k < 27 then 0x160511364c12c4a9204610e431063c0e8390dc358d22f8ae2b096210761c0541003c0e8340c022001f8cd else 0x1a06017c5d16e5794c5293a4c92c428fe360ce2d8b02a8a22589221078150380d82c0a81401802001fa33)) else (if k < 30 then (if k < 29 then 0x15a559485093c4791a408f63c0ee3a0dc328be2d0b2288961f86a1904e1083a0d0300901e05806001fbe5 else 0x13e4e120469184490e421063f0fa370d22e0b22889a250901e0721b0641604e118360a8280780a001fd41) else (if k < 31 then 0x1c26d1a4689985e9725b95c5293e4f12648118451083a8b429896250881f0761c85e1684c09006001fe85 else 0x1725996057154529484b12a49120469083a0de358d02b0a82889a250901d86619052120400d816002004d)))))
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def w12 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x16e5915e5713e4c928498fe3c0ec3a8e4360ce320bc2a8a82909e24080188601504a110300981200201d7 else 0x1825d16859150529404e9324b9103d8f2398e0348ba2d8b0240841e8781704a0a8200500e030060020357) else (if k < 3 then 0x1525313e4d12e4992246916410da350cc320c6308b62a8a22306e1b05c1404a0d82a098200480200204e9 else 0x1625393649120469124390c3e8e8358d02e0b42c8ac2688a15052138481183c0a81e070160480a0020647)) else (if k < 6 then (if k < 5 then 0x1544e1364a92046918420f43c0ee3a0de358ca2b8a225090208761c852138461003a0c0220780c00207af else 0x18a5f95a5414a511424d9304791a439063d8f4348c42e0ac2709a210701a85e1003c0d01e04004002090b) else (if k < 7 then 0x1865e1725a160521244811e46114408fc3d8ee3a0c6300b42c8a6288941d84c120340a81e0300a0020aa9 else 0x17c5d9324b128469083b0e6348c2300a42889c26092218841f878158541403e0e03209014030060020c3f))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x198639685914c529464f92846914429043e0f6360c62e8a22588c1d06c1705a1584e0c012018020020dbf else 0x15a5595450938499144490e420fa3a8d6330ca2f8ba2b8a62407c1c05e148460d02a090160300a0020f5f) else (if k < 11 then 0x12646918439003e8f63c0ea3a0e2378d6330c02989020870198641805e148421003c0a8240601600210c7 else 0x18e631825d16a591564d132429023c8f0390de360bc2d0aa278801d06e158480f0380c8300781a00211f7)) else (if k < 14 then (if k < 13 then 0x1364c9304b11e4610c408fa3d0f03a8e2360d22e0b42a09a240821f07219060150460b82804806002139d else 0x13c4d92649114448f03a8e8330be2e8b82708e2087c1e0721a86617854108400d82e0901e0300400214e1) else (if k < 15 then 0x1885f17a5795c54922410fe3f0f83c0ea380d4348cc278962408c1e8781b866128480981e0380c0021623 else 0x14e4d9304b126439003e8f43c0e2370d8348c6310b2280882086c1804c1083a0d8300a0220280400217b7)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x1aa619826016e571585013449920410fe3c0e6380d82c0aa27096230721b868168540d82406008002190b else 0x1545414a5212a479184390c3f0f63a0e4328c42f8a8298a02508e20860160521202e0901e058100021ab7) else (if k < 19 then 0x13c4c12a4992047918451083a8e4358d22e8b22a0a6258901f0781d86a16858108360a024070060021c2b else 0x1a06516857956501324b11a45110428fc3d8e0350cc2d8b42c0921e8721b8420f82c078180500c0021d79)) else (if k < 22 then (if k < 21 then 0x1645594a519404b92c499144410a3d8f23b0ea398e0338c82b886210781b866108380d82a0600c0021f3b else 0x1745994a5113e4d92c491184490c3f0ea3a0c62f8b42a0a22808e1d86c148481003a0d81e0700a00220a5) else (if k < 23 then 0x1805e96c599625694a4d92a409003d0f0310ba2c8ae2a09c268821f86c17858138460e830060120022225 else 0x158559465013a4390a3d8f23b0d8350d2330c8308ae270902107e1c86e1684a0f8380a81e0500e00223af))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x1384d932469184490e400f0378d8330ca2e0ae2b0a02107e1f0781a866148481183c0d82e0901e002250d else 0x17a5d16e579565314a4f934489204390a3c0e6360d22f0b62c0aa258841885c158300981201802002265b) else (if k < 27 then 0x1785d1685815a5595051136449063f0ea3a0de370cc2e0a6288881f878178521302a0881e0600600227dd else 0x1444c12649112439083e8f0330c42e8b8298a2240881f86a19864178400d02a0a01e0580c028040022963)) else (if k < 30 then (if k < 29 then 0x1805d96a579404e122420e6380d8348cc2e8b62c0a226096240741a05c1683c0d8320a8200600c0022ab7 else 0x1826017059162529344a126438fe360ce330c62f0ba2a8a4270962408c2187e188420c81e060120022c43) else (if k < 31 then 0x1c26f1b86397a5a1565493a4e134499083f8c22d8b42b8aa290962306c1a062128481102a0980c0022dcf else 0x1605413c4e1364991843906400fc3d8f43a0e2370d2330ba2889c240821904c1202207818018040022f99)))))
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def w13 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x18c5f96c5a1625414a4910841900360d6348cc310be2d0ae2887e1c066178521183c0d0240880c0023101 else 0x18c5f97a5e1605713e4d92446114431023c0e4378d8348c02b08e22888210821b0480a82807806002329f) else (if k < 3 then 0x17a58154539444f9384a9244610e418e8390dc2f8ac268962408a2087c198641203a0a8280580c0023437 else 0x1866017a5b15c4d93049118418f03a8d6340ca300b42c89a2408a21070198581183c0e8360480a00235bd)) else (if k < 6 then (if k < 5 then 0x150511284992245908411023e0ea380da348ce318bc2d0aa29092228801b0600d8320901e038060023765 else 0x16e5a95c5314a4b92845904390de368ce318b02a89e270981e8781b066158501383c0a8240800200238c1) else (if k < 7 then 0x15c5514a521424c118438fc3d0ea390de330c02b0942087c1b05e16858148400d8340a828058120023a31 else 0x18c5e96859962569444f12647918408f0370d8330c6310be2687e1c864178541083c0e82e090180023b93))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x16c5895a5514a4c1204790c3d8f43c0ea348c62f8b22b896250721a8641785a130400e822060060023d37 else 0x1404e93846910421043f8f0360d2330c22d8ae2889c260921f8741705a1504a1203c0a81a038020023ec1) else (if k < 11 then 0x14a4f9384c92a4912046106408f6390de340c02f8b429894220841f8661684c118420f024058060024019 else 0x1c4699a06497c5d9745b95852946511404e128420fc3d8ec3a8c22e8aa2587a1b85c0d8240801a0024173)) else (if k < 14 then (if k < 13 then 0x1705b96a5494c51934459103e0ec398d8350c82d8aa2a09c228801b86618856140420f02607802002434d else 0x150529404c92c4390a408f23c0ec398de320b62c0aa2a0a22287e1985c168480e0240801e0500200244d3) else (if k < 15 then 0x13e4d12c48914420fe3b0e0368d8338b429096230801f8781b8561404e110420d82c0901a060140024629 else 0x15a559544f902400fc3a0d0300be2d0ac288a0258942107e1e076160460d0300b8280701602806002477b)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x16257152531444e11a441083c8f0380d2300b62d0aa29090228841b86c1884a0f82a0981e0500200248e1 else 0x156549444f938499224811c3f8f03a8d4348c627896218842007a1e0721b0681403e0a812020020024a49) else (if k < 19 then 0x1ba6b99862984599605514a521304690c408dc348b22b0a825894240841e07017854138400e8220024ba7 else 0x1625293e4c920479184490e408ee340ae2a0a6240821f87c1b06a180541384c0b82406012028060024d63)) else (if k < 22 then (if k < 21 then 0x1404e1344a12246914429023c8ec398d2300bc2d89c2588c22874198621803e0c0260800c018020024ec9 else 0x1444d92a45112430f43c0e2358d2318c42809c240821e0721b0641784e118400e8240881e060060025015) else (if k < 23 then 0x1825b95c5494a4f9384b9284811a3d8de348c02d8b42c0a22308a2007e1d066110420982402002002515d else 0x16c5715a5414a511324c112438f63c0ee388d02a0a625894220821f87c1c86418058150460480400252e5))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x14a5093e4d920469144390c3b8e4388d02e8b42b0a8298a225894228781c06a180520e8340b80a002545f else 0x17a5c16a5795c501384b12647116410fe390de368d4348c82f0841704e128360c01e0480e0300800255e3) else (if k < 27 then 0x1ac639765013a4c92c4a122451023d8ce318b42a0a4248781c85a1585013844108380b01a038060025763 else 0x150539324c11a461143e8ea370d2330ca310be2e0b4298961f0781c84c1204610034090220300a0025915)) else (if k < 30 then (if k < 29 then 0x1805a968579585593a4991042102398d2308bc2d09e2408c1e86e1a05c1504a0f8320c0260480e0025a75 else 0x1745a9444f93a4d116421023f8fc398de330bc2d0aa2a096218801c86c1a0501203e0c830060020025bfb) else (if k < 31 then 0x17a5d970529444e92c4a120428f8390d8338c8318bc2a0a4278962187415050138420b018038060025d7b else 0x14e5113c4d932481184490e3d0ee388d8348c6310ba2b89c2688a1f8761684e1183c0a01e040040025ef7)))))
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def w14 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x198641865c960559545092c49120328ae2b0a82408e210821c86616852138400e83607016030040026047 else 0x1ce729be661865f16a5a16454132489203c0e6378d8318bc2c08a2007e1e86e188601581a0500800261e3) else (if k < 3 then 0x1725b956551384b12a478f03a0de360c6310b4250841f8761a866168521384c1183a0a01e0581200263b9 else 0x12a4992446112431083f0fa3c0ee3a0e4348ca318b82889a250821f0661484e120460e8280881c0026533)) else (if k < 6 then (if k < 5 then 0x186611725a1665712c4911a461083d0f03a8d2330c62c89a258942107215048118300a81c0600c002665f else 0x18e62170579525294450138440fe3f0e4378da348c62f0a227898240861e0721705a1103c0d82a00267ef) else (if k < 7 then 0x196629785414a4f13249918408fa3d8f43b8e4360be2d09c250821e0761c8601604c0c01e0701000269a1 else 0x17e58954541424f114420fa3d0ea3a0de370cc2b088208781a85e16854118400d82e0a0240600a0026b3f))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x19e631845c96c4d9304b11e4510e431003d8f43b8ea310be2b89c258881905e168460e824048040026ccb else 0x150519445011c46914438f2380de360ce308c02b89c260901f87a1d06e168541283c0e02a038020026e73) else (if k < 11 then 0x150539424e130469183c0ea358ca2b8ac2809c238881c8661805e16852130481082a0a018028040026fd1 else 0x1885d9685895c549444f9344990e42104330c22d8a827898218781c86e170440b02a09820078180027131)) else (if k < 14 then (if k < 13 then 0x150521304b12a4790e409003d0ea390d8348c6310ba2e0ae2a0a62588a2087e190580d82e0781c00272c5 else 0x168581565394a4f11e461083f0f63c0e8388d2328be2b8a22807e19060130481183608816028060027427) else (if k < 15 then 0x1745c16a5a15652946501324b90e411023f0d2338ba2c0a22308a2107a1b066140420f8240801400275b1 else 0x17a5b9645314a501224811a458f83c0d8300bc2d8b42a8a2260962308a1f85c110320c024050080027737)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x1d4701ba691a2611745093e4f1324a92447918408fa3b8ac2508a1e06c160520b8280901c0300600278b3 else 0x12c4a92046114419023f0f03a0e2370c62f8b22b0a02588e1f8701a8661384c120420c02a058060027a93) else (if k < 19 then 0x1705795c5494a4711a3e0f23c0e0368d2308c02a09e228801e86e19850128440f0320b02a030080027bdb else 0x1885b9505314a5193e4690a411023f0f2360d4320ba2c0aa2789c1b062170480f0300a81e050120027d4f)) else (if k < 22 then (if k < 21 then 0x15c551424d92c4a92447918408fa390dc348c02d0ac2a0881d87019052130481083c0d028030060027ee9 else 0x16055144509384c93046912421003d8de370be2e8a6288902087c1c06015046108400f0360d02e0028057) else (if k < 23 then 0x1745a9505314a519344a122458f0378d42e8b42789c2608c228801e86015850120420c81e0480800281c3 else 0x1c86a99c659925f9745c96c5a14450936479143a8d8330a22809a240841c05e168420d01e060060028345))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x1745b96a5793e4d12e4a120469143b0e6378da338bc2d8aa27098258841f856120440c82a0500c0028529 else 0x168569565413c491204510e408ee340b42c8ac2a0a6288a02107e1c04c1183c0c02e070120300a00286a5) else (if k < 27 then 0x1a4689845d1725b966559484f13248114408fc3b8e2370d82a0962107019060168520d01e0400a002882b else 0x17e5b95a541424e1364b11e4490e419003f0f63d0f0358d2330b820872190480f0340b82a0900600289d5)) else (if k < 30 then (if k < 29 then 0x150529364c92a4911a46114430f63b8e8388d02f8b22a0821f8781c06c1a866190521083a0a8280028b55 else 0x16457156531464e12c411023e0ec398e42f0ba2d0a8230841d06e1805c13844098240801a048060028ca9) else (if k < 31 then 0x1b0699a45c168549505293e4c920438f23b0de320c02e8b62d0aa2709819860140320a81e020020028e11 else 0x19263986601765c15c5313e4e910420f8398d2330c02f0a427896240861b05c1282608014030080028fc7)))))
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def w15 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x1b66a9a4651805f15e54950511344c90a3e0f03a8e6338c62f0aa2909e2708c1d0620f0360981e0029165 else 0x19e621765a1645594c529464e11a4410e428fe3c0ce320b0290a2270962107e1c8420b020060060029321) else (if k < 3 then 0x1745b1565394a511384a90c3e8f0358d2328b82d0a8288a0268941f064168541483c0e8280581200294c7 else 0x164549504c92247116439083b0e6380d8320c62d09c2308a200721b068180561404a0d8260780e0029651)) else (if k < 6 then (if k < 5 then 0x150529464f93a4b12647114428fe390d2318bc2e8a825890218741b05a1384a0b026078180500600297b9 else 0x16c569544f12648114448f63c0ea370d22e0b2258821f8781b06a1905a16054138400901e040040029917) else (if k < 7 then 0x1525114049920428fe3e0f0380da348cc308b42c0a82408c218801f8741b04e128440e024038080029a89 else 0x1a46318a5e14e509364911e421003d8f4388c42b0a22809c2687c18054120460b82a0a024058100029bff))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x1445093e499184490c408f03a8e8370d6328c62f8b2240841e072198641684e0d02a0881e0700a0029daf else 0x1785b1685894e4c12c47914400ee3a8e4360d026890220821f06016054130460e82207812028060029f11) else (if k < 11 then 0x15c569504f90e43106400fc3e8f0390ca2e8b42b0a02588e2207e1c06c160480d0300b82a0700a002a08b else 0x1464f9384d120429043d8da348c82d0b02a092230841e8741b0661704e1083e0e0300a8200500c002a1fd)) else (if k < 14 then (if k < 13 then 0x192631885e95c549505013e4e1324590e428e4360d22f0b62a098258801e8741b8661883e03006002a347 else 0x1a06618c6217c5e9705a164549464d11a439023f0f83c0d2338c8300b62308a110420e01201802002a4eb) else (if k < 15 then 0x16257150539324c1264610c42100370d2330c42e0b2268942287e1c86a17846108400f01e07010002a691 else 0x1825d168559504f9284510a411023c0e4368d2300bc2e8aa2587e1885613848108320781402006002a7f7)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x1805a962531324b1284991a438fe3b0d4338c02e8b62a8a425892210741a0661083c0601403802002a983 else 0x1d4709bc6c1a2661925c9604690e3d0de370d2340ca2d09a2408420864150481183a0c02a08812002ab0b) else (if k < 19 then 0x1a4629865e16e599625514a4f12c4a920430f0348be2e8a628094208781c864138460f03a07010002ace5 else 0x1444c928499224710a421043b0ea378ce330c02d8b428898230861d06618056140480d81a06002002ae8d)) else (if k < 22 then (if k < 21 then 0x1464e92e4a11a4390a410f63c8f03a8e6360d42b89c2588c2187e1e0721a05c128481082a09002002afd7 else 0x14a511284991a410ea380d4308c02d8b42b89c23086210781c8681705a15850120320b02a03802002b121) else (if k < 23 then 0x1765a164571524890a411023f8ec398e0318b42b8aa2a096248861a060108380d82c0982406818002b271 else 0x1a6661925f16a5915e559504b92c4a122458fc3e0d8338c02f0aa2608a1f86c170561404e0a824002b3eb))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x19c6197a5b16858954521444f9304b12a498fc3e8ea378d0328c62b8ac268961985a1603a0880c002b5b5 else 0x1785d154529484e13247918430f03b8e4388d2328ba298a2250821e06a18052120460c02e04810002b765) else (if k < 27 then 0x1625792648920458f03b0e0368d2338c8318c22a0a42789c218801b86215854138420b0260900e002b8e3 else 0x1344b914439043f0f83c0ce300aa278982588c2007e1e8741b0601704e12032098240801a0480c002ba5d)) else (if k < 30 then (if k < 29 then 0x16255952529384d1264711a439023f0e4378da2f0b62a8a2240861c86e1a04a1103e0b01403008002bb9b else 0x1544f92046914409003a0e4388d2318c42f8ac2888e210821e0761c066160481083a090160480a002bd05) else (if k < 31 then 0x14a4890e429083d8ec360c8308c02d8ae2889624890230841d06e198601705a0a81a0500e03006002be5f else 0x1565414a4e12e451023f0e6368d2320ba2c0aa27096248801f8781986215850138480f03205012002bfc1)))))
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def w16 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x1fc7b1ea701b6631745a1504b1204791a431063c0ee370be2a09c220761c06a0e8340901e07016002c11f else 0x1aa661865e9705b964529104390a3f0f63c8de350bc2d8b42a8a8288981f86e170380c82007808002c327) else (if k < 3 then 0x19e6717a5894a5213e4c12c4a9244610e419023f0ea348d02d0a0258942405e1684e100360a828002c4d3 else 0x1204590e3f0f23c0ea378da350d2320aa2a09e2608c2287a1e06c1704e110360a8260781803802002c681)) else (if k < 6 then (if k < 5 then 0x1905f97259954529444d92649120449083f0f43b8d2340ae288a0268821d864148400f03607816002c7a3 else 0x154539384c92c4610e420fc3a8e2360ca300ba2807e1f0721905e12046108360d0280781003006002c93b) else (if k < 7 then 0x19e641866117a5d1725a1625394a4f912418ee378be288a0228821d8701b05e118340a01c06004002ca91 else 0x15653938481063d0ee3a0e4378dc2c8ae288a0268962508a2087c1c066168580c0280881c0600c002cc35))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x186601785a15a5594e4f1364c91a45112418fc3d8de370d22e0b42b8841f87019042100100300a002cd91 else 0x1905e9785b9605414a4c92a408f0388de348c62d0a8288a0250821e0641604e130460b82a05806002cf2f) else (if k < 11 then 0x1805a956519404e9384c9043b0d8348cc308ba2c0aa26086210741c86e1705a0f0360c82a09006002d0c5 else 0x1545293e4791844908408fa3d8ea390dc310ba2b8a8298a0268941f0761805e16842100360b80a002d247)) else (if k < 14 then (if k < 13 then 0x1765894c5192e4b122471144410a421043f0e0360d2320ae288861a0661805c0f0380a82408018002d3b3 else 0x1324b1284410a3f0f63c8de368c62d8b42a8a8288922287419862180561203c0e0300a8200781a002d533) else (if k < 15 then 0x1444e12c499204610e430fc3a0e4330ca318be2809a250902287016852138400f0360c0220700c002d667 else 0x19a661926197c5d1625795c529404b9204711a438fc2d8b42a898228781885c1404e0b01203002002d7bb)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x190631805b16256956551424f12c469143a0dc2f8a2270962408e21072120420b8240881e04006002d967 else 0x1384c12648118421023e8f43b8e8370d2340ae250901b05e16858148400f0340c02a0880c02804002daf9) else (if k < 19 then 0x1a4679986397c5a14a5112c481023e0ec380ce318bc2c0ae2a8a82186e18054110320b00e02006002dc47 else 0x1a4679966498a601785b1604b12446912418fa3d8f0348841f0781c85a130420d822078180300a002ddf9)) else (if k < 22 then (if k < 21 then 0x1805e9725b1665894a4d92a47918400f0348cc310a828096220781c86c17854138420b8240700a002dfa3 else 0x15e5314a4d1324b120440f63c8e6390de360c82d09e26096248841e8781d05a140440e02a04808002e127) else (if k < 23 then 0x18c5d1725b9625514e511424d9264791a4610e3d0f0330be2e8b82b0a2270841e066150521203c002e28b else 0x15e5314a4b1224510a3d8ea398e0330c22e8b026096248841f874170500f8380c82a0681803006002e41b))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x1aa6918059950511324a912438f0390d0330ae298a0268902287e1f06a1684e1003a0d8240781c002e57f else 0x1845e9745815a529424f93c4e11a4510c418f634894238821f86c1a860138460f0340a0240580a002e735) else (if k < 27 then 0x1785c96c55142421003f0f43a8e8358ba2d0ac2989a258882087e1c06a198600f0360d02a0300a002e8c1 else 0x1a66919e66998649764e92e4b104408f2350d2318c02f0962187a1a066188541403c0c82004808002ea3f)) else (if k < 30 then (if k < 29 then 0x14e5113c4c91a460fa3c0e8388de348cc328be2809a210701805e15046108400d02a0a01e06006002ebeb else 0x184601725995a5293e4d92c499203e8f43c0ea388d2330c42b8a62587e1b0641803a0881e07018002ed3b) else (if k < 31 then 0x1845e96c5a162569504c9304390c3b8d6318be2e0b426896250821f87c1c84e118420e82e0a024002eec1 else 0x154539324c12c49914439083e8ea390d8340c62e0ae298a026872178540d8300b8220781c04804002f047)))))
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def w17 (k : ℕ) : ℕ := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x196631725814a4f138439023f0fa3a0de360d0328a22387e1e07019052138480f0300b82807812002f1a3 else 0x16e569424c924418fa3d8f43c0dc360ca300b827096220701a85e16854130420901e060160400a002f34d) else (if k < 3 then 0x1565292c48914428fc398e0360d4348a42709624890218841e07215854120420f82c0901e0600e002f4bf else 0x1d8721c26d19c661905d168559324b11a3f0ee318c4300a82107e1b060138460c02a078160400c002f617)) else (if k < 6 then (if k < 5 then 0x15c5594a5092c4a9264910e408fa3d0f0328c62d0a0268942408a1d8721c06616854138280580c002f809 else 0x15c56152519404d12843908410e6390e0330c6308bc2a89c2408a1e0741c86e1805a0e0300b01e002f975) else (if k < 7 then 0x1a66918e6097c5b95c4811a438e6390d8320ba2d8a82789221074198601684e0c02a0801e04808002faef else 0x1504e9324b928429043f8f03b0ea398c2300b62c0aa27096248841f850120360c82c0600e01802002fc99))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x1b6691a26317a5d166571324a9003e8e2378d2318c42f8a61e0701a8641805a1604e0e82407806002fdf1 else 0x17a5915e5714a4e934499143e0f6390d8330c22e8b02909e2308a218781684a0f0380981a05012002ffab) else (if k < 11 then 0x1745b96a5895e541464e92c4a0fe3f0f0398d8348c22d8b02a89c2607e1d06618056150360500c003012b else 0x1665895c5213c4c93046114449023d8e4358ba280942087e1805a1604e130420d8300b8120180400302ad)) else (if k < 14 then (if k < 13 then 0x16255150499244791a4610e400fa3d0e8360d6348a0268821f8661805a1484c100240881603006003042d else 0x1725b9625714e4c93049918439023b8ea360d6340c62d0b2268962208218054108360c02807804003059b) else (if k < 15 then 0x18c619805594e4c924449063d8e8370d6348c42e8ac298a22407e1a866130400d02a090220300a003071b else 0x17c5b96251944469143f8de350d2338c22a8962408c2107e1d0721b86612848080180380c0180200308ab)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x19a621865d164571384892045914440f63c8ec368ce320c02f0a8288922107e1b866138380c8240030a2b else 0x16a529444a126471103f0f03b0d8308b62c0ae2a8a22488c1d0721a066170540f0320a824080140030bd5) else (if k < 19 then 0x1705a162571525194049922438fe3a8e4380c62f0b42b8a827096200721503c0981e06814038060030d43 else 0x1e0739aa6819863986579565313e4d12245102390d8348ce318c02f084198561403e0e01a050020030ebd)) else (if k < 22 then (if k < 21 then 0x16e56156541464b128471103f8fc3c0ea338b62a8a42408c1e8781d0680f83c0a824080180380200310a3 else 0x1965f9785b1605594e529364b10e420fc3e8f63d0e2330ca2f8a62709a23870168520f02808804003121f) else (if k < 23 then 0x12447914419023e8f63a0e4370ba2b0a8298a228094220821f8781b06a18052118300a0160300600313bd else 0x1906317e5e96e5714a5213c4690e408f0388de2a0a6280942287e1a866190581183c0a0240480c00314e9))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x18c5e1745c96e5815c541384a91e46102400f63c0e8348c42e8a82508a1c0641683c0701603006003168d else 0x1a66799a661805d9564f9023f0f0380da350c82f0b62b8a8258862107a1b05a1404e0f02a06012003182f) else (if k < 27 then 0x16c58156541424c0ea3a0de330ca300be298a02709a2207e1f0721c0601785a15052108340580600319db else 0x17e5d168589605414a4c12649118400fc3c0e2330c02f8ac2709a25890180340b82a0a0240600a0031b61)) else (if k < 30 then (if k < 29 then 0x1a4619725b1685896056944509384c126490f4388a62709a240882087e1905e0f0340a010030060031ce7 else 0x1745b96a5a15e5013e4b920450f83b0d2300b62a8a8270982107e168561404e0e0320780c020060031e8f) else (if k < 31 then 0x1865f16e57950529404e1344891a451043e0f2378d4348c62889e2607e1b8661805c10832098240032015 else 0x154541444f132499184490e420fa3c0e4370d6348d0330ba2e0b22407e1c86a178540d8280600a003219d)))))
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def w18 (k : ℕ) : ℕ := (if k < 10 then (if k < 5 then (if k < 2 then (if k < 1 then 0x1b26c1a666194639886197a589445012045908408e0330c8288901a0661885c128440f0300b01e00322f7 else 0x1264891a4410e420fe3c8f0390e0350c8308bc2d8ae2a8a824072128481103c0a826078180480c00324b9) else (if k < 3 then 0x1b6661664d92c4a91e46906400fc348ca2e8b228094238881f8781a84e120461083a0a81c028060032605 else (if k < 4 then 0x182591585494a4a122459023f8f63a8e6348aa2a09c2588c218801f8721a0600b0260901e0601400327bf else 0x1424d9304992446914439003d8de358be2e0b42709a2408e1e0721a864148460d8340a00c028040032953))) else (if k < 7 then (if k < 6 then 0x166541424d92c4811e408fc3a0d2340c62a0a228096238841d86c1484e0e8340a0240780c028060032a97 else 0x1785895a551505293843908418fc3d0ea378c42f8b42b0a02107e1f0781805e1684c118400d82e0032c05) else (if k < 8 then 0x1484f124431023f0fa3c0ee3a0e4340ca318c42d0ac250842087e1d86a130480e83007816048100032d85 else (if k < 9 then 0x1ae65992641745c956551504f12c4a91e3f0f6360d0310a82508a2086c1a8601484c10828090120032ecf else 0x156529485113e4c12a4811a438f03b8ea390dc330c6300b82b8ac28096240821d85e0f02a0880a0033085)))) else (if k < 15 then (if k < 12 then (if k < 11 then 0x16a54950519404c9204590a408f23c0d8320c62f0ba2d8a828898228741805a138440f0320500c00331e5 else 0x1565394a4c11e439083f0f4370d8348cc300ba2b0a2280961e05e16854118360d02e0a822058040033367) else (if k < 13 then 0x13449922481163e0f63a8d2338cc2e8aa2909624086200781d0601404e1283c0e02c0781a0480e00334c1 else (if k < 14 then 0x1a064986609765d16e541444b92646914440ea378ce308b6290a21e060168560f8360c82c078180033605 else 0x1745a968591565414a50128499103c0ec360d2338cc308c02d8961b86815848108380d8320b00c00337a9))) else (if k < 17 then (if k < 16 then 0x1986116e58156551484e1144390c418ee388d2328c42b08e228761b066160521083c0d0280400a003391f else 0x150519324b1224811c3e0f63b0ea398e0360ae2a09e2488a2186818854140440c830098140480e0033abb) else (if k < 18 then 0x1d0721c26e1aa6999e609745912c4a11c3d8f2398d4348ce2e8aa290902187e1e0661503c0a8200033c1d else (if k < 19 then 0x1ba6d1ae6799664990601785c968539444d8ea360d2330ca2e0a62807e1e0701a85e168280880c0033df3 else 0x118400d0060033fb5)))))
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def pword (k : ℕ) : ℕ := (if (k/32) < 9 then (if (k/32) < 4 then (if (k/32) < 2 then (if (k/32) < 1 then w0 (k%32) else w1 (k%32)) else (if (k/32) < 3 then w2 (k%32) else w3 (k%32))) else (if (k/32) < 6 then (if (k/32) < 5 then w4 (k%32) else w5 (k%32)) else (if (k/32) < 7 then w6 (k%32) else (if (k/32) < 8 then w7 (k%32) else w8 (k%32))))) else (if (k/32) < 14 then (if (k/32) < 11 then (if (k/32) < 10 then w9 (k%32) else w10 (k%32)) else (if (k/32) < 12 then w11 (k%32) else (if (k/32) < 13 then w12 (k%32) else w13 (k%32)))) else (if (k/32) < 16 then (if (k/32) < 15 then w14 (k%32) else w15 (k%32)) else (if (k/32) < 17 then w16 (k%32) else (if (k/32) < 18 then w17 (k%32) else w18 (k%32))))))

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def point (i : ℕ) : ℕ :=
  let w := pword (i/32)
  (w &&& 262143) + ((w >>> (18+10*(i%32))) &&& 1023)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def validAt (i : ℕ) : Bool := if 19045 ≤ i then true else
  decide (point i < 212992) && piMask.testBit (point i) &&
    decide (i=0 ∨ point (i-1)<point i)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def windowPi (b : ℕ) : ℕ := (Vector.packed piMask >>> (512*b)) % 2^512
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def windowBits (b : ℕ) : ℕ := (piMask >>> (512*b)) % 2^512

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def nibPi (n : ℕ) : ℕ :=
  let x := n+1
  let b := x/32
  (if b=0 then 0 else (windowPi ((b-1)/16) >>> (32*((b-1)%16))) &&& 4294967295) +
    Vector.pc32 ((windowBits (b/16) >>> (32*(b%16))) % 2^(x%32))


set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def sumB (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if a < b then f a else 0
  | k+1, a, b => if b ≤ a then 0 else
      sumB f k a b + sumB f k (a+2^k) b
end OMA.SemiprimeSeven.Indexed

namespace OMA.SemiprimeSeven.Indexed
open Anchor Medium
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem data : Wheel.allBlock validAt 15 0 = true := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem entry {i : ℕ} (hi : i < 19045) : point i ≤ 212991 ∧ (point i).Prime ∧
    (i=0 ∨ point (i-1)<point i) := by
  have h := Wheel.allBlock_spec _ _ _ data i (by omega) (by omega)
  simp only [validAt,if_neg (by omega : ¬19045 ≤ i),Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨by omega, (mask_iff _ (by omega)).mp h.1.2,h.2⟩

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem increasing {j : ℕ} (hj : j<19045) : ∀ i < j, point i < point j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have ht : point j < point (j+1) := ((entry hj).2.2.resolve_left (by omega))
    intro i hi
    rcases lt_or_eq_of_le (show i ≤ j by omega) with hl|rfl
    · exact (ih (by omega) i hl).trans ht
    · exact ht

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def all := (List.range 19045).map point

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem all_sorted : all.Pairwise (·<·) := by
  rw [all,List.pairwise_map]
  apply List.Pairwise.imp_of_mem (l:=List.range 19045) _ (List.pairwise_lt_range)
  intro a b _ hb hab
  exact increasing (List.mem_range.mp hb) _ hab

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem all_span : Span 2 212991 all := by
  have sub : all.toFinset ⊆ Nat.primesLE 212991 := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    have ht := entry (List.mem_range.mp hi)
    exact Nat.mem_primesLE.mpr ⟨ht.1,ht.2.1⟩
  have eq : all.toFinset = Nat.primesLE 212991 := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [List.toFinset_card_of_nodup (all_sorted.imp (fun h => Nat.ne_of_lt h)),
      Nat.primesLE_card_eq_primeCounting,← compact_correct (by decide : 212991 < 262144)]
    change compactPi 212991 ≤ ((List.range 19045).map point).length
    rw [List.length_map,List.length_range]
    decide +kernel
  refine ⟨all_sorted,fun p => ?_⟩
  rw [← List.mem_toFinset,eq,Nat.mem_primesLE]
  exact ⟨fun ⟨hl,hp⟩ => ⟨hp,hp.two_le,hl⟩,fun h => ⟨h.2.2,h.1⟩⟩

end OMA.SemiprimeSeven.Indexed

namespace OMA.SemiprimeSeven.Indexed
open Anchor Medium Lehmer A357741Sieve Finset

theorem subdigit (w b k : ℕ) (hk : k ≤ 32) :
    (((w >>> (512*(b/16))) % 2^512) >>> (32*(b%16))) % 2^k =
      (w >>> (32*b)) % 2^k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases h : i < k
  · have hs : 32*(b%16)+i<512 := by omega
    have he : 512*(b/16)+(32*(b%16)+i)=32*b+i := by omega
    simp [h,hs,he]
  · simp [h]

theorem nib_eq (n : ℕ) : nibPi n=compactPi n := by
  unfold nibPi compactPi Vector.tabPrefix windowBits windowPi
  let x := n+1
  let b := x/32
  change (if b=0 then 0 else _)+_=(if b=0 then 0 else _)+_
  apply congrArg₂ Nat.add
  · split_ifs
    · rfl
    · rw [show (4294967295:ℕ)=2^32-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
        Nat.and_two_pow_sub_one_eq_mod,subdigit _ _ _ le_rfl]
  · rw [subdigit _ _ _ (by omega)]


theorem rank_point {i : ℕ} (hi : i < 19045) : (point i-1).primeCounting=i := by
  have hpi := entry hi
  have he : Nat.primesLE (point i-1)=(range i).image point := by
    ext p
    rw [Nat.mem_primesLE,mem_image]
    constructor
    · rintro ⟨hb,hp⟩
      have hm := (all_span.mem p).mpr ⟨hp,hp.two_le,by omega⟩
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
      have hj' := List.mem_range.mp hj
      refine ⟨j,mem_range.mpr ?_,rfl⟩
      by_contra! h
      rcases lt_or_eq_of_le h with hl|rfl
      · have := increasing hj' i hl
        omega
      · have := hp.two_le
        omega
    · rintro ⟨j,hj,rfl⟩
      have lt := mem_range.mp hj
      have h := increasing hi j lt
      exact ⟨by omega,(entry (lt.trans hi)).2.1⟩
  rw [← Nat.primesLE_card_eq_primeCounting,he,card_image_iff.mpr,card_range]
  intro x hx y hy heq
  have h1 := mem_range.mp hx
  have h2 := mem_range.mp hy
  rcases lt_trichotomy x y with h|h|h
  · have := increasing (h2.trans hi) x h
    omega
  · exact h
  · have := increasing (h1.trans hi) y h
    omega

theorem point_le_iff {i : ℕ} (hi : i < 19045) (t : ℕ) :
    point i ≤ t ↔ i < t.primeCounting := by
  have he := rank_point hi
  have hh := rank_prime_succ (entry hi).2.1
  constructor
  · intro h
    have := Nat.monotone_primeCounting h
    omega
  · intro h
    by_contra! hu
    have := Nat.monotone_primeCounting (show t ≤ point i-1 by omega)
    omega

theorem last_count : (212991:ℕ).primeCounting=19045 := by
  rw [←compact_correct (by decide)]
  decide +kernel

theorem window_sum (a z : ℕ) (ha : 0<a) (hz : z ≤ 212991) (f : ℕ → ℕ) :
    ∑ j ∈ Ico (a-1).primeCounting z.primeCounting, f (point j) =
      ∑ p ∈ (Icc a z).filter Nat.Prime, f p := by
  let J := Ico (a-1).primeCounting z.primeCounting
  have bound := (Nat.monotone_primeCounting hz).trans_eq last_count
  have he : (Icc a z).filter Nat.Prime=J.image point := by
    ext p
    rw [mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨hl,hu⟩,hp⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ((all_span.mem p).mpr ⟨hp,hp.two_le,hu.trans hz⟩)
      have hb := List.mem_range.mp hi
      refine ⟨i,mem_Ico.mpr ⟨?_,(point_le_iff hb z).mp hu⟩,rfl⟩
      have hh := point_le_iff hb (a-1)
      omega
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨hl,hu⟩ := mem_Ico.mp hi
      have hb : i<19045 := hu.trans_le bound
      have hh := point_le_iff hb (a-1)
      exact ⟨⟨by omega,(point_le_iff hb z).mpr hu⟩,(entry hb).2.1⟩
  rw [he,Finset.sum_image]
  intro i hi j hj heq
  exact (rank_point ((mem_Ico.mp hi).2.trans_le bound)).symm.trans
    ((congrArg (fun p : ℕ => (p-1).primeCounting) heq).trans (rank_point ((mem_Ico.mp hj).2.trans_le bound)))

theorem sumB_spec (f : ℕ → ℕ) (k a b : ℕ) :
    sumB f k a b = ∑ j ∈ Ico a (min b (a+2^k)), f j := by
  induction k generalizing a with
  | zero =>
    rw [sumB]
    by_cases h : a<b
    · simp [h]
    · simp [h,Nat.min_eq_left (show b ≤ a+1 by omega),Finset.Ico_eq_empty (by omega : ¬a<b)]
  | succ k ih =>
    rw [sumB]
    by_cases h : b ≤ a
    · rw [if_pos h,Ico_eq_empty (by omega : ¬ a < min b (a+2^(k+1)))]
      simp
    · rw [if_neg h,ih,ih]
      have he : a+2^k+2^k=a+2^(k+1) := by omega
      rw [he]
      by_cases hm : b ≤ a+2^k
      · rw [Nat.min_eq_left hm,Nat.min_eq_left (by omega : b ≤ a+2^(k+1)),
          Ico_eq_empty (by omega : ¬ a+2^k < b),sum_empty,Nat.add_zero]
      · have hb : a+2^k ≤ b := Nat.le_of_lt (Nat.lt_of_not_ge hm)
        have ht := Nat.le_add_right (a+2^k) (2^k)
        rw [he] at ht
        have hm' : a+2^k ≤ min b (a+2^(k+1)) := le_min hb ht
        rw [Nat.min_eq_right hb,sum_Ico_consecutive f (Nat.le_add_right a (2^k)) hm']

end OMA.SemiprimeSeven.Indexed

namespace OMA.SemiprimeSeven.Indexed
open Anchor Medium Lehmer Finset

theorem root_cap {y : ℕ} (hy : y ≤ X/2) : y.sqrt ≤ 212991 ∧ y.sqrt.primeCounting ≤ 16384 := by
  have h : y.sqrt ≤ (X/2).sqrt := Nat.sqrt_le_sqrt hy
  have hb : (X/2).sqrt ≤ 150000 := Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide))
  refine ⟨(h.trans hb).trans (by decide), (Nat.monotone_primeCounting (h.trans hb)).trans ?_⟩
  rw [←compact_correct (by decide : 150000 < 262144)]
  decide +kernel

theorem sum_primes {a y : ℕ} (ha : 1≤a) (hb : a ≤ 212992) (hy : y ≤ X/2)
    (f F : ℕ → ℕ) (correct : ∀ i < 19045, a ≤ point i → point i ≤ y.sqrt → f i=F (point i)) :
    sumB f 14 (nibPi (a-1)) (nibPi y.sqrt)= primeWeight a y F := by
  obtain ⟨hr,hn⟩ := root_cap hy
  rw [sumB_spec,nib_eq,nib_eq,compact_correct (by omega : a-1<262144),
    compact_correct (by omega : y.sqrt<262144),Nat.min_eq_left (by omega),
    primeWeight,← window_sum a y.sqrt ha hr F]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp hi
  have bound : i<19045 := by omega
  have h := point_le_iff bound (a-1)
  exact correct i bound (by omega) ((point_le_iff bound y.sqrt).mpr hhi)
end OMA.SemiprimeSeven.Indexed

namespace OMA.SemiprimeSeven.Vector
open SWAR
def buffer (blocks m : ℕ) : ℕ := compress 5 1 blocks m * gsF 32 blocks

theorem buffer_count {blocks j : ℕ} (hb : blocks*32 < 2^32) (hj : j<blocks) (m : ℕ) :
    digit 32 j (buffer blocks m) = Nat.count (fun i => m.testBit i = true) ((j+1)*32) := by
  have e (t : ℕ) (ht : t ≤ blocks) := compress_spec 5 blocks t m ht (w := 1) (by decide)
  have eqn (t : ℕ) (ht : t ≤ blocks) :
      laneSum 32 t (compress 5 1 blocks m) = Nat.count (fun i => m.testBit i = true) (t*32) := by
    simpa only [show (2:ℕ)^5 = 32 by decide,one_mul,laneSum_one_count] using e t ht
  unfold buffer
  rw [product_digit _ _ _ _ (by decide) hj,eqn _ (by omega)]
  rw [eqn _ le_rfl]
  exact (Nat.count_le _).trans_lt hb


theorem buffer_prefix (blocks m n : ℕ) (hb : blocks*32 < 2^32) (hn : n ≤ blocks*32) :
    tabPrefix m (buffer blocks m) n = Nat.count (fun i => m.testBit i = true) n := by
  let B := n/32
  have first :
      (if B=0 then 0 else (buffer blocks m >>> (32*(B-1))) &&& 4294967295) =
      Nat.count (fun i => m.testBit i = true) (32*B) := by
    by_cases hz : B=0
    · simp [hz]
    · simp only [if_neg hz]
      have hj : B-1<blocks := by dsimp [B]; omega
      have he := buffer_count hb hj m
      unfold digit at he
      rw [← pow_mul] at he
      rw [show (4294967295:ℕ)=2^32-1 by decide,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
      rw [he,show (B-1+1)*32=32*B by omega]
  have last : pc32 ((m >>> (32*B)) % 2^(n%32)) =
      Nat.count (fun i => m.testBit (32*B+i)=true) (n%32) := by
    rw [pc32_spec,SWAR.count_mod_two_pow (by omega : n%32 ≤ 32)]
    simp only [Nat.testBit_shiftRight]
  change _ + _ = _
  rw [first,last, ← Nat.count_add (fun i => m.testBit i = true)]
  congr 1
  dsimp [B]
  omega

end OMA.SemiprimeSeven.Vector

namespace OMA.SemiprimeSeven.RankBlock
open Medium A357741Sieve

def size : ℕ := 262144
def mask (b : ℕ) := sieveW (b*size) size (factors (b*size+size))
def localRank (b n : ℕ) := Vector.tabPrefix (mask b) (Vector.packed (mask b)) (n+1)

theorem local_correct {b n : ℕ} (hb : b < 224) (hn : n < size) :
    localRank b n = Nat.count (fun i => (b*size+i).Prime) (n+1) := by
  rw [localRank,Vector.tabPrefix_eq _ _ (by change n<262144 at hn; omega)]
  apply count_congr_lt
  intro i hi
  have top : b*size+size ≤ 8192^2 := by unfold size; omega
  have h := raw_window (u:=b*size) (v:=b*size+size) (by omega) top (i:=i) (by omega)
  simpa only [Nat.add_sub_cancel_left,mask] using h

private def startWord : ℕ → ℕ
  | 0 => 0x85b80081b3407da91079a0107594f0717f106d6b606958e06543306125205d0b9058ea3054c7b0509c104c6fd04840b0440d103fd0203b9650374f503307602eb4c02a5ca025fdb02193401d1e40189b201406900f5e200a97e0059d8000000
  | 1 => 0x1034d50ff7340fb9a70f7bcd0f3db80efff50ec23e0e84370e46580e08000dc9e00d8b5a0d4d370d0eb40cd0a50c91c50c533a0c14640bd57d0b96690b57770b18580ad9400a99bc0a5a1a0a1ad209db75099bb6095bd6091c1808dc0b089bc3
  | 2 => 0x17cef01792ae175699171a2616ddb716a1a516657c16291915ec7115afe415738f15376714fa9914be1614810c1444661407ea13cad2138e7313515b13142712d76e129a65125d7112202c11e32b11a5b411688f112b5910ed8010b04910726f
  | 3 => 0x1f42301f06f71ecbd21e90931e55321e1a051ddea71da3701d68241d2d5a1cf1fc1cb6781c7acc1c3ec81c03341bc7e51b8c281b509c1b15311ad9a31a9ded1a62101a262519ea7019aeab1972c01936c618fabe18bed91882a618468b180aed
  | 4 => 0x2698be265ea226247e25ea2725af5d25754a253a8725004b24c5a7248b0a24500a24157523dabf239ffe2364f2232a8f22efa622b5172279e9223f812204cd21c9d3218eef21543f21195020de4420a35a2068c4202dbb1ff3261fb87b1f7d49
  | 5 => 0x2dda4d2da09b2d66b22d2c9a2cf2b62cb8c32c7f342c453b2c0bda2bd1da2b98172b5e4f2b246b2aea5d2ab0392a76552a3c662a026429c818298dbe29538329191128df1928a4e7286aa82830b127f65627bc1527821a2747d9270d6826d311
  | 6 => 0x350a0434d0b734978e345e8f34256d33ebd033b24e3378bb333fa533060d32cca03292e73259a532202731e6ca31ad323173f1313ab131012a30c7cd308e403054b3301b132fe1782fa7f22f6e762f34a92efaf62ec1402e87d12e4dfe2e1427
  | 7 => 0x35435e
  | _ => 0

def start (b : ℕ) := (startWord (b/32) >>> (24*(b%32))) % 2^24

def startOK (b : ℕ) := if 224 ≤ b then true else
  decide (start (b+1) = start b + localRank b (size-1))

theorem start_exact (verified : Wheel.allBlock startOK 8 0=true) {b : ℕ} (hb : b ≤ 224) :
    start b = Nat.count Nat.Prime (b*size) := by
  induction b with
  | zero => decide +kernel
  | succ b ih =>
    have h := Wheel.allBlock_spec _ _ _ verified b (by omega) (by omega)
    simp only [startOK,if_neg (by omega : ¬224≤b),decide_eq_true_eq] at h
    rw [h,ih (by omega),local_correct (by omega) (by decide),show size-1+1=size by decide,Nat.succ_mul]
    conv_rhs => rw [Nat.count_add]

def pg (d : ℕ) := (X/d)/size
def rankAgrees (b d : ℕ) := decide (Medium.table d = start b + localRank b (X/d-b*size))
end OMA.SemiprimeSeven.RankBlock

namespace OMA.SemiprimeSeven.RankBlock
open Medium

def firstD (b : ℕ) := max 768 (X/((b+1)*size)+1)
def lastD (b : ℕ) := X/(b*size)
def depth (b : ℕ) := Nat.log 2 (lastD b - firstD b) + 1
def sample (b d : ℕ) := if lastD b < d then true else rankAgrees b d
def page (b : ℕ) := if b=0 ∨ 224≤b then true else
  Wheel.allBlock (sample b) (depth b) (firstD b)

theorem denominator_bounds {b d : ℕ} (hb : 0<b) (hd : 768≤d) (eq : pg d=b) :
    firstD b ≤ d ∧ d ≤ lastD b := by
  have hs : 0<size := by decide
  have hd' : 0<d := by omega
  have hb' : 0<b*size := Nat.mul_pos hb hs
  have hc : 0<(b+1)*size := Nat.mul_pos (by omega) hs
  change (X/d)/size=b at eq
  have up : X/d < (b+1)*size := (Nat.div_lt_iff_lt_mul hs).mp (by omega)
  have lo : b*size ≤ X/d := (Nat.le_div_iff_mul_le hs).mp eq.ge
  have left : X/((b+1)*size)<d := (Nat.div_lt_iff_lt_mul hc).mpr (by
    rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul hd').mp up)
  have right : d ≤ X/(b*size) := (Nat.le_div_iff_mul_le hb').mpr (by
    rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd').mp lo)
  exact ⟨max_le hd (by omega),right⟩

theorem page_table (starts : Wheel.allBlock startOK 8 0=true) (pages : Wheel.allBlock page 8 0=true)
    {d : ℕ} (hd : 768 ≤ d) (hz : size ≤ X/d) : Medium.table d=(X/d).primeCounting := by
  let z := X/d
  let b := pg d
  have pos : 0<b := Nat.div_pos hz (by decide : 0<size)
  have htop : z<224*size :=
    (Nat.div_le_div_left hd (by decide : 0<768)).trans_lt (by decide : X/768 < 224*size)
  have hb : b<224 := (Nat.div_lt_iff_lt_mul (by decide : 0<size)).mpr htop
  obtain ⟨lo,hi⟩ := denominator_bounds pos hd (rfl : pg d=b)
  have data := Wheel.allBlock_spec _ _ _ pages b (by omega) (by omega)
  have he : ¬(b=0 ∨ 224≤b) := by omega
  simp only [page,if_neg he] at data
  have span : lastD b-firstD b < 2 ^ depth b := Nat.lt_pow_succ_log_self (by decide) _
  have sel := Wheel.allBlock_spec _ _ _ data d lo (by omega)
  simp only [sample,if_neg (Nat.not_lt.mpr hi),rankAgrees,decide_eq_true_eq] at sel
  have rem_eq : b*size+z%size=z := by simpa only [b,pg,z,Nat.mul_comm] using Nat.div_add_mod z size
  change Medium.table d = start b + localRank b (z-b*size) at sel
  rw [show z-b*size=z%size by omega,start_exact starts hb.le,local_correct hb (Nat.mod_lt _ (by decide))] at sel
  rw [← Nat.count_add] at sel
  change Medium.table d=Nat.count Nat.Prime (z+1)
  simpa only [←Nat.add_assoc,rem_eq] using sel

def value (z : ℕ) := if z < 262144 then Indexed.nibPi z else Medium.table (X/z)

theorem pageQuotient (starts : Wheel.allBlock startOK 8 0 = true)
    (blocks : Wheel.allBlock page 8 0 = true) {d : ℕ} (hd : 768 ≤ d) :
    value (X/d) = (X/d).primeCounting := by
  unfold value
  split_ifs with h
  · rw [Indexed.nib_eq,Anchor.compact_correct h]
  · have hbound : d < 262144 := by
      by_contra! he
      have hu : X/d ≤ X/262144 := Nat.div_le_div_left he (by decide)
      have hz : X/262144 < 262144 := by decide
      omega
    have hdpos : 0<d := by omega
    have hpos : 0<X/d := by omega
    have hr : X%d < X/d := (Nat.mod_lt X hdpos).trans_le (by omega)
    have eq : X/(X/d) = d := by
      calc X/(X/d) = (X%d + (X/d)*d)/(X/d) := by conv_lhs => lhs; rw [← Nat.mod_add_div X d,Nat.mul_comm d]
           _ = d := by rw [Nat.add_mul_div_left _ _ hpos,Nat.div_eq_of_lt hr,zero_add]
    rw [eq]
    exact page_table starts blocks hd (Nat.le_of_not_gt h)

end OMA.SemiprimeSeven.RankBlock

namespace OMA.SemiprimeSeven.RankBlock
open Wheel
set_option maxRecDepth 60000 in
private theorem s0 : allBlock startOK 3 0=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s8 : allBlock startOK 3 8=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s16 : allBlock startOK 3 16=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s24 : allBlock startOK 3 24=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s32 : allBlock startOK 3 32=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s40 : allBlock startOK 3 40=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s48 : allBlock startOK 3 48=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s56 : allBlock startOK 3 56=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s64 : allBlock startOK 3 64=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s72 : allBlock startOK 3 72=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s80 : allBlock startOK 3 80=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s88 : allBlock startOK 3 88=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s96 : allBlock startOK 3 96=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s104 : allBlock startOK 3 104=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s112 : allBlock startOK 3 112=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s120 : allBlock startOK 3 120=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s128 : allBlock startOK 3 128=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s136 : allBlock startOK 3 136=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s144 : allBlock startOK 3 144=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s152 : allBlock startOK 3 152=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s160 : allBlock startOK 3 160=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s168 : allBlock startOK 3 168=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s176 : allBlock startOK 3 176=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s184 : allBlock startOK 3 184=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s192 : allBlock startOK 3 192=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s200 : allBlock startOK 3 200=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s208 : allBlock startOK 3 208=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s216 : allBlock startOK 3 216=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem s224 : allBlock startOK 5 224=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem starts_ok : allBlock startOK 8 0=true := (allBlock_join startOK 7 0 (allBlock_join startOK 6 0 (allBlock_join startOK 5 0 (allBlock_join startOK 4 0 (allBlock_join startOK 3 0 s0 s8) (allBlock_join startOK 3 16 s16 s24)) (allBlock_join startOK 4 32 (allBlock_join startOK 3 32 s32 s40) (allBlock_join startOK 3 48 s48 s56))) (allBlock_join startOK 5 64 (allBlock_join startOK 4 64 (allBlock_join startOK 3 64 s64 s72) (allBlock_join startOK 3 80 s80 s88)) (allBlock_join startOK 4 96 (allBlock_join startOK 3 96 s96 s104) (allBlock_join startOK 3 112 s112 s120)))) (allBlock_join startOK 6 128 (allBlock_join startOK 5 128 (allBlock_join startOK 4 128 (allBlock_join startOK 3 128 s128 s136) (allBlock_join startOK 3 144 s144 s152)) (allBlock_join startOK 4 160 (allBlock_join startOK 3 160 s160 s168) (allBlock_join startOK 3 176 s176 s184))) (allBlock_join startOK 5 192 (allBlock_join startOK 4 192 (allBlock_join startOK 3 192 s192 s200) (allBlock_join startOK 3 208 s208 s216)) s224)))
set_option maxRecDepth 60000 in
private theorem p0 : allBlock page 0 0=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_85196 : allBlock (sample 1) 10 85196=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_86220 : allBlock (sample 1) 10 86220=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_87244 : allBlock (sample 1) 10 87244=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_88268 : allBlock (sample 1) 10 88268=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_89292 : allBlock (sample 1) 10 89292=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_90316 : allBlock (sample 1) 10 90316=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_91340 : allBlock (sample 1) 10 91340=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_92364 : allBlock (sample 1) 10 92364=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_93388 : allBlock (sample 1) 10 93388=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_94412 : allBlock (sample 1) 10 94412=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_95436 : allBlock (sample 1) 10 95436=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_96460 : allBlock (sample 1) 10 96460=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_97484 : allBlock (sample 1) 10 97484=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_98508 : allBlock (sample 1) 10 98508=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_99532 : allBlock (sample 1) 10 99532=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_100556 : allBlock (sample 1) 10 100556=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_101580 : allBlock (sample 1) 10 101580=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_102604 : allBlock (sample 1) 10 102604=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_103628 : allBlock (sample 1) 10 103628=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_104652 : allBlock (sample 1) 10 104652=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_105676 : allBlock (sample 1) 10 105676=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_106700 : allBlock (sample 1) 10 106700=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_107724 : allBlock (sample 1) 10 107724=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_108748 : allBlock (sample 1) 10 108748=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_109772 : allBlock (sample 1) 10 109772=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_110796 : allBlock (sample 1) 10 110796=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_111820 : allBlock (sample 1) 10 111820=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_112844 : allBlock (sample 1) 10 112844=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_113868 : allBlock (sample 1) 10 113868=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_114892 : allBlock (sample 1) 10 114892=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_115916 : allBlock (sample 1) 10 115916=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_116940 : allBlock (sample 1) 10 116940=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_117964 : allBlock (sample 1) 10 117964=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_118988 : allBlock (sample 1) 10 118988=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_120012 : allBlock (sample 1) 10 120012=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_121036 : allBlock (sample 1) 10 121036=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_122060 : allBlock (sample 1) 10 122060=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_123084 : allBlock (sample 1) 10 123084=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_124108 : allBlock (sample 1) 10 124108=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_125132 : allBlock (sample 1) 10 125132=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_126156 : allBlock (sample 1) 10 126156=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_127180 : allBlock (sample 1) 10 127180=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_128204 : allBlock (sample 1) 10 128204=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_129228 : allBlock (sample 1) 10 129228=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_130252 : allBlock (sample 1) 10 130252=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_131276 : allBlock (sample 1) 10 131276=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_132300 : allBlock (sample 1) 10 132300=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_133324 : allBlock (sample 1) 10 133324=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_134348 : allBlock (sample 1) 10 134348=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_135372 : allBlock (sample 1) 10 135372=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_136396 : allBlock (sample 1) 10 136396=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_137420 : allBlock (sample 1) 10 137420=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_138444 : allBlock (sample 1) 10 138444=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_139468 : allBlock (sample 1) 10 139468=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_140492 : allBlock (sample 1) 10 140492=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_141516 : allBlock (sample 1) 10 141516=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_142540 : allBlock (sample 1) 10 142540=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_143564 : allBlock (sample 1) 10 143564=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_144588 : allBlock (sample 1) 10 144588=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_145612 : allBlock (sample 1) 10 145612=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_146636 : allBlock (sample 1) 10 146636=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_147660 : allBlock (sample 1) 10 147660=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_148684 : allBlock (sample 1) 10 148684=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_149708 : allBlock (sample 1) 10 149708=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_150732 : allBlock (sample 1) 10 150732=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_151756 : allBlock (sample 1) 10 151756=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_152780 : allBlock (sample 1) 10 152780=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_153804 : allBlock (sample 1) 10 153804=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_154828 : allBlock (sample 1) 10 154828=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_155852 : allBlock (sample 1) 10 155852=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_156876 : allBlock (sample 1) 10 156876=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_157900 : allBlock (sample 1) 10 157900=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_158924 : allBlock (sample 1) 10 158924=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_159948 : allBlock (sample 1) 10 159948=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_160972 : allBlock (sample 1) 10 160972=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_161996 : allBlock (sample 1) 10 161996=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_163020 : allBlock (sample 1) 10 163020=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_164044 : allBlock (sample 1) 10 164044=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_165068 : allBlock (sample 1) 10 165068=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_166092 : allBlock (sample 1) 10 166092=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_167116 : allBlock (sample 1) 10 167116=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_168140 : allBlock (sample 1) 10 168140=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_169164 : allBlock (sample 1) 10 169164=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_170188 : allBlock (sample 1) 10 170188=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_171212 : allBlock (sample 1) 12 171212=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_175308 : allBlock (sample 1) 13 175308=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1_183500 : allBlock (sample 1) 15 183500=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p1 : page 1=true := (allBlock_join (sample 1) 16 85196 (allBlock_join (sample 1) 15 85196 (allBlock_join (sample 1) 14 85196 (allBlock_join (sample 1) 13 85196 (allBlock_join (sample 1) 12 85196 (allBlock_join (sample 1) 11 85196 (allBlock_join (sample 1) 10 85196 p1_85196 p1_86220) (allBlock_join (sample 1) 10 87244 p1_87244 p1_88268)) (allBlock_join (sample 1) 11 89292 (allBlock_join (sample 1) 10 89292 p1_89292 p1_90316) (allBlock_join (sample 1) 10 91340 p1_91340 p1_92364))) (allBlock_join (sample 1) 12 93388 (allBlock_join (sample 1) 11 93388 (allBlock_join (sample 1) 10 93388 p1_93388 p1_94412) (allBlock_join (sample 1) 10 95436 p1_95436 p1_96460)) (allBlock_join (sample 1) 11 97484 (allBlock_join (sample 1) 10 97484 p1_97484 p1_98508) (allBlock_join (sample 1) 10 99532 p1_99532 p1_100556)))) (allBlock_join (sample 1) 13 101580 (allBlock_join (sample 1) 12 101580 (allBlock_join (sample 1) 11 101580 (allBlock_join (sample 1) 10 101580 p1_101580 p1_102604) (allBlock_join (sample 1) 10 103628 p1_103628 p1_104652)) (allBlock_join (sample 1) 11 105676 (allBlock_join (sample 1) 10 105676 p1_105676 p1_106700) (allBlock_join (sample 1) 10 107724 p1_107724 p1_108748))) (allBlock_join (sample 1) 12 109772 (allBlock_join (sample 1) 11 109772 (allBlock_join (sample 1) 10 109772 p1_109772 p1_110796) (allBlock_join (sample 1) 10 111820 p1_111820 p1_112844)) (allBlock_join (sample 1) 11 113868 (allBlock_join (sample 1) 10 113868 p1_113868 p1_114892) (allBlock_join (sample 1) 10 115916 p1_115916 p1_116940))))) (allBlock_join (sample 1) 14 117964 (allBlock_join (sample 1) 13 117964 (allBlock_join (sample 1) 12 117964 (allBlock_join (sample 1) 11 117964 (allBlock_join (sample 1) 10 117964 p1_117964 p1_118988) (allBlock_join (sample 1) 10 120012 p1_120012 p1_121036)) (allBlock_join (sample 1) 11 122060 (allBlock_join (sample 1) 10 122060 p1_122060 p1_123084) (allBlock_join (sample 1) 10 124108 p1_124108 p1_125132))) (allBlock_join (sample 1) 12 126156 (allBlock_join (sample 1) 11 126156 (allBlock_join (sample 1) 10 126156 p1_126156 p1_127180) (allBlock_join (sample 1) 10 128204 p1_128204 p1_129228)) (allBlock_join (sample 1) 11 130252 (allBlock_join (sample 1) 10 130252 p1_130252 p1_131276) (allBlock_join (sample 1) 10 132300 p1_132300 p1_133324)))) (allBlock_join (sample 1) 13 134348 (allBlock_join (sample 1) 12 134348 (allBlock_join (sample 1) 11 134348 (allBlock_join (sample 1) 10 134348 p1_134348 p1_135372) (allBlock_join (sample 1) 10 136396 p1_136396 p1_137420)) (allBlock_join (sample 1) 11 138444 (allBlock_join (sample 1) 10 138444 p1_138444 p1_139468) (allBlock_join (sample 1) 10 140492 p1_140492 p1_141516))) (allBlock_join (sample 1) 12 142540 (allBlock_join (sample 1) 11 142540 (allBlock_join (sample 1) 10 142540 p1_142540 p1_143564) (allBlock_join (sample 1) 10 144588 p1_144588 p1_145612)) (allBlock_join (sample 1) 11 146636 (allBlock_join (sample 1) 10 146636 p1_146636 p1_147660) (allBlock_join (sample 1) 10 148684 p1_148684 p1_149708)))))) (allBlock_join (sample 1) 15 150732 (allBlock_join (sample 1) 14 150732 (allBlock_join (sample 1) 13 150732 (allBlock_join (sample 1) 12 150732 (allBlock_join (sample 1) 11 150732 (allBlock_join (sample 1) 10 150732 p1_150732 p1_151756) (allBlock_join (sample 1) 10 152780 p1_152780 p1_153804)) (allBlock_join (sample 1) 11 154828 (allBlock_join (sample 1) 10 154828 p1_154828 p1_155852) (allBlock_join (sample 1) 10 156876 p1_156876 p1_157900))) (allBlock_join (sample 1) 12 158924 (allBlock_join (sample 1) 11 158924 (allBlock_join (sample 1) 10 158924 p1_158924 p1_159948) (allBlock_join (sample 1) 10 160972 p1_160972 p1_161996)) (allBlock_join (sample 1) 11 163020 (allBlock_join (sample 1) 10 163020 p1_163020 p1_164044) (allBlock_join (sample 1) 10 165068 p1_165068 p1_166092)))) (allBlock_join (sample 1) 13 167116 (allBlock_join (sample 1) 12 167116 (allBlock_join (sample 1) 11 167116 (allBlock_join (sample 1) 10 167116 p1_167116 p1_168140) (allBlock_join (sample 1) 10 169164 p1_169164 p1_170188)) p1_171212) p1_175308)) p1_183500))
set_option maxRecDepth 60000 in
private theorem p2_56797 : allBlock (sample 2) 10 56797=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_57821 : allBlock (sample 2) 10 57821=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_58845 : allBlock (sample 2) 10 58845=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_59869 : allBlock (sample 2) 10 59869=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_60893 : allBlock (sample 2) 10 60893=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_61917 : allBlock (sample 2) 10 61917=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_62941 : allBlock (sample 2) 10 62941=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_63965 : allBlock (sample 2) 10 63965=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_64989 : allBlock (sample 2) 10 64989=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_66013 : allBlock (sample 2) 10 66013=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_67037 : allBlock (sample 2) 10 67037=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_68061 : allBlock (sample 2) 10 68061=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_69085 : allBlock (sample 2) 10 69085=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_70109 : allBlock (sample 2) 10 70109=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_71133 : allBlock (sample 2) 10 71133=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_72157 : allBlock (sample 2) 10 72157=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_73181 : allBlock (sample 2) 10 73181=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_74205 : allBlock (sample 2) 10 74205=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_75229 : allBlock (sample 2) 10 75229=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_76253 : allBlock (sample 2) 10 76253=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_77277 : allBlock (sample 2) 10 77277=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_78301 : allBlock (sample 2) 10 78301=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_79325 : allBlock (sample 2) 10 79325=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_80349 : allBlock (sample 2) 10 80349=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_81373 : allBlock (sample 2) 10 81373=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_82397 : allBlock (sample 2) 10 82397=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_83421 : allBlock (sample 2) 10 83421=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_84445 : allBlock (sample 2) 10 84445=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2_85469 : allBlock (sample 2) 12 85469=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p2 : page 2=true := (allBlock_join (sample 2) 14 56797 (allBlock_join (sample 2) 13 56797 (allBlock_join (sample 2) 12 56797 (allBlock_join (sample 2) 11 56797 (allBlock_join (sample 2) 10 56797 p2_56797 p2_57821) (allBlock_join (sample 2) 10 58845 p2_58845 p2_59869)) (allBlock_join (sample 2) 11 60893 (allBlock_join (sample 2) 10 60893 p2_60893 p2_61917) (allBlock_join (sample 2) 10 62941 p2_62941 p2_63965))) (allBlock_join (sample 2) 12 64989 (allBlock_join (sample 2) 11 64989 (allBlock_join (sample 2) 10 64989 p2_64989 p2_66013) (allBlock_join (sample 2) 10 67037 p2_67037 p2_68061)) (allBlock_join (sample 2) 11 69085 (allBlock_join (sample 2) 10 69085 p2_69085 p2_70109) (allBlock_join (sample 2) 10 71133 p2_71133 p2_72157)))) (allBlock_join (sample 2) 13 73181 (allBlock_join (sample 2) 12 73181 (allBlock_join (sample 2) 11 73181 (allBlock_join (sample 2) 10 73181 p2_73181 p2_74205) (allBlock_join (sample 2) 10 75229 p2_75229 p2_76253)) (allBlock_join (sample 2) 11 77277 (allBlock_join (sample 2) 10 77277 p2_77277 p2_78301) (allBlock_join (sample 2) 10 79325 p2_79325 p2_80349))) (allBlock_join (sample 2) 12 81373 (allBlock_join (sample 2) 11 81373 (allBlock_join (sample 2) 10 81373 p2_81373 p2_82397) (allBlock_join (sample 2) 10 83421 p2_83421 p2_84445)) p2_85469)))
set_option maxRecDepth 60000 in
private theorem p3_42598 : allBlock (sample 3) 10 42598=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p3_43622 : allBlock (sample 3) 10 43622=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p3_44646 : allBlock (sample 3) 10 44646=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p3_45670 : allBlock (sample 3) 10 45670=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p3_46694 : allBlock (sample 3) 10 46694=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p3_47718 : allBlock (sample 3) 10 47718=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p3_48742 : allBlock (sample 3) 10 48742=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p3_49766 : allBlock (sample 3) 10 49766=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p3_50790 : allBlock (sample 3) 10 50790=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p3_51814 : allBlock (sample 3) 10 51814=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p3_52838 : allBlock (sample 3) 10 52838=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p3_53862 : allBlock (sample 3) 10 53862=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p3_54886 : allBlock (sample 3) 10 54886=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p3_55910 : allBlock (sample 3) 10 55910=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p3_56934 : allBlock (sample 3) 11 56934=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p3 : page 3=true := (allBlock_join (sample 3) 13 42598 (allBlock_join (sample 3) 12 42598 (allBlock_join (sample 3) 11 42598 (allBlock_join (sample 3) 10 42598 p3_42598 p3_43622) (allBlock_join (sample 3) 10 44646 p3_44646 p3_45670)) (allBlock_join (sample 3) 11 46694 (allBlock_join (sample 3) 10 46694 p3_46694 p3_47718) (allBlock_join (sample 3) 10 48742 p3_48742 p3_49766))) (allBlock_join (sample 3) 12 50790 (allBlock_join (sample 3) 11 50790 (allBlock_join (sample 3) 10 50790 p3_50790 p3_51814) (allBlock_join (sample 3) 10 52838 p3_52838 p3_53862)) (allBlock_join (sample 3) 11 54886 (allBlock_join (sample 3) 10 54886 p3_54886 p3_55910) p3_56934)))
set_option maxRecDepth 60000 in
private theorem p4_34079 : allBlock (sample 4) 10 34079=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p4_35103 : allBlock (sample 4) 10 35103=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p4_36127 : allBlock (sample 4) 10 36127=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p4_37151 : allBlock (sample 4) 10 37151=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p4_38175 : allBlock (sample 4) 10 38175=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p4_39199 : allBlock (sample 4) 10 39199=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p4_40223 : allBlock (sample 4) 10 40223=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p4_41247 : allBlock (sample 4) 10 41247=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p4_42271 : allBlock (sample 4) 10 42271=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p4_43295 : allBlock (sample 4) 10 43295=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p4_44319 : allBlock (sample 4) 11 44319=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p4_46367 : allBlock (sample 4) 12 46367=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p4 : page 4=true := (allBlock_join (sample 4) 13 34079 (allBlock_join (sample 4) 12 34079 (allBlock_join (sample 4) 11 34079 (allBlock_join (sample 4) 10 34079 p4_34079 p4_35103) (allBlock_join (sample 4) 10 36127 p4_36127 p4_37151)) (allBlock_join (sample 4) 11 38175 (allBlock_join (sample 4) 10 38175 p4_38175 p4_39199) (allBlock_join (sample 4) 10 40223 p4_40223 p4_41247))) (allBlock_join (sample 4) 12 42271 (allBlock_join (sample 4) 11 42271 (allBlock_join (sample 4) 10 42271 p4_42271 p4_43295) p4_44319) p4_46367))
set_option maxRecDepth 60000 in
private theorem p5_28399 : allBlock (sample 5) 10 28399=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p5_29423 : allBlock (sample 5) 10 29423=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p5_30447 : allBlock (sample 5) 10 30447=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p5_31471 : allBlock (sample 5) 10 31471=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p5_32495 : allBlock (sample 5) 10 32495=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p5_33519 : allBlock (sample 5) 10 33519=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p5_34543 : allBlock (sample 5) 11 34543=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p5 : page 5=true := (allBlock_join (sample 5) 12 28399 (allBlock_join (sample 5) 11 28399 (allBlock_join (sample 5) 10 28399 p5_28399 p5_29423) (allBlock_join (sample 5) 10 30447 p5_30447 p5_31471)) (allBlock_join (sample 5) 11 32495 (allBlock_join (sample 5) 10 32495 p5_32495 p5_33519) p5_34543))
set_option maxRecDepth 60000 in
private theorem p6_24342 : allBlock (sample 6) 10 24342=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p6_25366 : allBlock (sample 6) 10 25366=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p6_26390 : allBlock (sample 6) 10 26390=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p6_27414 : allBlock (sample 6) 10 27414=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p6 : page 6=true := (allBlock_join (sample 6) 11 24342 (allBlock_join (sample 6) 10 24342 p6_24342 p6_25366) (allBlock_join (sample 6) 10 26390 p6_26390 p6_27414))
set_option maxRecDepth 60000 in
private theorem p7_21299 : allBlock (sample 7) 10 21299=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p7_22323 : allBlock (sample 7) 10 22323=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p7_23347 : allBlock (sample 7) 10 23347=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p7_24371 : allBlock (sample 7) 10 24371=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p7 : page 7=true := (allBlock_join (sample 7) 11 21299 (allBlock_join (sample 7) 10 21299 p7_21299 p7_22323) (allBlock_join (sample 7) 10 23347 p7_23347 p7_24371))
set_option maxRecDepth 60000 in
private theorem p8_18933 : allBlock (sample 8) 10 18933=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p8_19957 : allBlock (sample 8) 10 19957=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p8_20981 : allBlock (sample 8) 10 20981=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p8_22005 : allBlock (sample 8) 10 22005=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p8 : page 8=true := (allBlock_join (sample 8) 11 18933 (allBlock_join (sample 8) 10 18933 p8_18933 p8_19957) (allBlock_join (sample 8) 10 20981 p8_20981 p8_22005))
set_option maxRecDepth 60000 in
private theorem p9_17040 : allBlock (sample 9) 10 17040=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p9_18064 : allBlock (sample 9) 10 18064=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p9 : page 9=true := (allBlock_join (sample 9) 10 17040 p9_17040 p9_18064)
set_option maxRecDepth 60000 in
private theorem p10 : allBlock page 0 10=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p11 : allBlock page 0 11=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p12 : allBlock page 0 12=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p13 : allBlock page 0 13=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p14 : allBlock page 0 14=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p15 : allBlock page 0 15=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p16 : allBlock page 1 16=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p18 : allBlock page 1 18=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p20 : allBlock page 1 20=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p22 : allBlock page 1 22=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p24 : allBlock page 1 24=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p26 : allBlock page 1 26=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p28 : allBlock page 1 28=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p30 : allBlock page 1 30=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p32 : allBlock page 2 32=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p36 : allBlock page 2 36=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p40 : allBlock page 2 40=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p44 : allBlock page 2 44=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p48 : allBlock page 2 48=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p52 : allBlock page 2 52=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p56 : allBlock page 2 56=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p60 : allBlock page 2 60=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p64 : allBlock page 2 64=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p68 : allBlock page 2 68=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p72 : allBlock page 2 72=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p76 : allBlock page 2 76=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p80 : allBlock page 2 80=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p84 : allBlock page 2 84=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p88 : allBlock page 2 88=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p92 : allBlock page 2 92=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p96 : allBlock page 2 96=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p100 : allBlock page 2 100=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p104 : allBlock page 2 104=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p108 : allBlock page 2 108=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p112 : allBlock page 2 112=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p116 : allBlock page 2 116=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p120 : allBlock page 2 120=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p124 : allBlock page 2 124=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p128 : allBlock page 2 128=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p132 : allBlock page 2 132=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p136 : allBlock page 2 136=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p140 : allBlock page 2 140=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p144 : allBlock page 2 144=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p148 : allBlock page 2 148=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p152 : allBlock page 2 152=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p156 : allBlock page 2 156=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p160 : allBlock page 2 160=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p164 : allBlock page 2 164=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p168 : allBlock page 2 168=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p172 : allBlock page 2 172=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p176 : allBlock page 2 176=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p180 : allBlock page 2 180=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p184 : allBlock page 2 184=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p188 : allBlock page 2 188=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p192 : allBlock page 2 192=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p196 : allBlock page 2 196=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p200 : allBlock page 2 200=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p204 : allBlock page 2 204=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p208 : allBlock page 2 208=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p212 : allBlock page 2 212=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p216 : allBlock page 2 216=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p220 : allBlock page 2 220=true := by decide +kernel
set_option maxRecDepth 60000 in
private theorem p224 : allBlock page 5 224=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem pages_ok : allBlock page 8 0=true := (allBlock_join page 7 0 (allBlock_join page 6 0 (allBlock_join page 5 0 (allBlock_join page 4 0 (allBlock_join page 3 0 (allBlock_join page 2 0 (allBlock_join page 1 0 (allBlock_join page 0 0 p0 p1) (allBlock_join page 0 2 p2 p3)) (allBlock_join page 1 4 (allBlock_join page 0 4 p4 p5) (allBlock_join page 0 6 p6 p7))) (allBlock_join page 2 8 (allBlock_join page 1 8 (allBlock_join page 0 8 p8 p9) (allBlock_join page 0 10 p10 p11)) (allBlock_join page 1 12 (allBlock_join page 0 12 p12 p13) (allBlock_join page 0 14 p14 p15)))) (allBlock_join page 3 16 (allBlock_join page 2 16 (allBlock_join page 1 16 p16 p18) (allBlock_join page 1 20 p20 p22)) (allBlock_join page 2 24 (allBlock_join page 1 24 p24 p26) (allBlock_join page 1 28 p28 p30)))) (allBlock_join page 4 32 (allBlock_join page 3 32 (allBlock_join page 2 32 p32 p36) (allBlock_join page 2 40 p40 p44)) (allBlock_join page 3 48 (allBlock_join page 2 48 p48 p52) (allBlock_join page 2 56 p56 p60)))) (allBlock_join page 5 64 (allBlock_join page 4 64 (allBlock_join page 3 64 (allBlock_join page 2 64 p64 p68) (allBlock_join page 2 72 p72 p76)) (allBlock_join page 3 80 (allBlock_join page 2 80 p80 p84) (allBlock_join page 2 88 p88 p92))) (allBlock_join page 4 96 (allBlock_join page 3 96 (allBlock_join page 2 96 p96 p100) (allBlock_join page 2 104 p104 p108)) (allBlock_join page 3 112 (allBlock_join page 2 112 p112 p116) (allBlock_join page 2 120 p120 p124))))) (allBlock_join page 6 128 (allBlock_join page 5 128 (allBlock_join page 4 128 (allBlock_join page 3 128 (allBlock_join page 2 128 p128 p132) (allBlock_join page 2 136 p136 p140)) (allBlock_join page 3 144 (allBlock_join page 2 144 p144 p148) (allBlock_join page 2 152 p152 p156))) (allBlock_join page 4 160 (allBlock_join page 3 160 (allBlock_join page 2 160 p160 p164) (allBlock_join page 2 168 p168 p172)) (allBlock_join page 3 176 (allBlock_join page 2 176 p176 p180) (allBlock_join page 2 184 p184 p188)))) (allBlock_join page 5 192 (allBlock_join page 4 192 (allBlock_join page 3 192 (allBlock_join page 2 192 p192 p196) (allBlock_join page 2 200 p200 p204)) (allBlock_join page 3 208 (allBlock_join page 2 208 p208 p212) (allBlock_join page 2 216 p216 p220))) p224)))
set_option maxRecDepth 60000 in
theorem verified_quotient {d : ℕ} (hd : 768 ≤ d) : value (Medium.X/d) = (Medium.X/d).primeCounting := pageQuotient starts_ok pages_ok hd
end OMA.SemiprimeSeven.RankBlock

namespace OMA.SemiprimeSeven.Cube
open Anchor Indexed Lehmer A357741Sieve
def M : ℕ := 1048576
def cp (k : ℕ) := point (k+6)
def lev : ℕ → ℕ
  | 0 => 17
  | k+1 => cp k+1

def layer : ℕ → ℕ
  | 0 => sieveW 0 M basePrimes
  | k+1 => stepW 0 M (cp k) (layer k)

def pMask := sieveW 0 M ds
def readCount (m n : ℕ) := Vector.tabPrefix m (Vector.buffer 32768 m) (n+1)

def count : ℕ → ℕ → ℕ
  | 0, n => base n
  | k+1, n =>
    if n < M then
      if n < (cp k+1)^2 then readCount pMask n else readCount (layer (k+1)) n
    else count k n - (count k (n/cp k) - (k+6))

end OMA.SemiprimeSeven.Cube

namespace OMA.SemiprimeSeven.Cube
open Anchor Indexed A357741Sieve

theorem cp_prime {k : ℕ} (hk : k+6<19045) : (cp k).Prime := (entry hk).2.1

theorem next_info {k : ℕ} (hk : k+6<19045) :
    lev k ≤ cp k ∧ ∀ n, lev k ≤ n → n < cp k → ¬n.Prime := by
  cases k with
  | zero =>
    have h : lev 0=cp 0 := by decide +kernel
    exact ⟨h.le, fun _ hl hu _ => by omega⟩
  | succ k =>
    have inc := increasing hk (k+6) (by omega)
    change cp k+1 ≤ cp (k+1) ∧ _
    refine ⟨inc,?_⟩
    intro n hl hu hp
    have upper := (entry hk).1
    have hm := (all_span.mem n).mpr ⟨hp,hp.two_le,hu.le.trans upper⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    have hj' := List.mem_range.mp hj
    change point (k+6)+1 ≤ point j at hl
    change point j < point (k+1+6) at hu
    by_cases he : k+6<j
    · rcases lt_or_eq_of_le (show k+1+6 ≤ j by omega) with h|h
      · have := increasing hj' _ h
        omega
      · rw [h] at hu
        omega
    · rcases lt_or_eq_of_le (show j ≤ k+6 by omega) with h|rfl
      · have := increasing (show k+6<19045 by omega) j h
        omega
      · omega

def divisors : ℕ → List ℕ
  | 0 => Lehmer.basePrimes
  | k+1 => divisors k ++ [cp k]

theorem div_spec {k : ℕ} (hk : k+6<19045) (q : ℕ) :
    q∈divisors k ↔ q.Prime ∧ q < lev k := by
  induction k with
  | zero => exact Lehmer.base_members
  | succ k ih =>
    have hh : k+6<19045 := by omega
    have ⟨hle,gap⟩ := next_info hh
    rw [divisors,List.mem_append,List.mem_singleton,ih hh]
    change (q.Prime ∧ q<lev k ∨ q=cp k) ↔ q.Prime ∧ q<cp k+1
    constructor
    · rintro (⟨hp,hl⟩|rfl)
      · exact ⟨hp,by omega⟩
      · exact ⟨cp_prime hh,by omega⟩
    · rintro ⟨hp,hu⟩
      by_cases hl : q < lev k
      · exact .inl ⟨hp,hl⟩
      · exact .inr (by by_contra hn; exact gap q (by omega) (by omega) hp)

theorem layer_eq (k : ℕ) : layer k=sieveW 0 M (divisors k) := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [layer,divisors,sieveW,List.foldl_append] using congrArg (stepW 0 M (cp k)) ih

theorem algebra {k n : ℕ} (hk : k+6<19045) (hn : 2≤n) :
    (∀ d ∈ divisors k, ¬(2*d≤n ∧ d∣n)) ↔ n.Prime ∨ lev k ≤ n.minFac := by
  constructor
  · intro safe
    by_cases hp : n.Prime
    · exact .inl hp
    · right
      by_contra! hsmall
      have hf := Nat.minFac_prime (by omega : n ≠ 1)
      have hq := hf.two_le.trans (Nat.minFac_le_div (by omega) hp)
      have hs : 2*n.minFac ≤ n := (Nat.mul_le_mul_right _ hq).trans_eq
        (Nat.div_mul_cancel (Nat.minFac_dvd n))
      exact safe _ ((div_spec hk _).mpr ⟨hf,hsmall⟩) ⟨hs,Nat.minFac_dvd n⟩
  · rintro (hp|h) d hd ⟨ht,hdiv⟩
    · have he := (Nat.prime_dvd_prime_iff_eq ((div_spec hk _).mp hd).1 hp).mp hdiv
      have := hp.two_le
      omega
    · have ⟨pd,hl⟩ := (div_spec hk _).mp hd
      have := Nat.minFac_le_of_dvd pd.two_le hdiv
      omega

theorem read_spec {m n : ℕ} (hn : n<M) :
    readCount m n = Nat.count (fun i => m.testBit i=true) (n+1) :=
  Vector.buffer_prefix 32768 m (n+1) (by decide) hn

theorem layer_count {k n : ℕ} (hk : k+6<19045) (hn : n<M) :
    readCount (layer k) n = (stage (lev k) n).card := by
  rw [read_spec hn,Nat.count_eq_card_filter_range]
  congr 1
  ext j
  rw [mem_stage,Finset.mem_filter,Finset.mem_range]
  by_cases he : j<n+1
  · rw [layer_eq,testBit_sieveW (by omega : j<M) _ (fun d hd => ((div_spec hk _).mp hd).1.pos)]
    simp only [Nat.zero_add]
    by_cases hj : 2≤j
    · rw [algebra hk hj]
      simp [he,hj,(show j ≤ n by omega)]
    · simp [he,hj]
  · omega

theorem prime_count {n : ℕ} (hn : n<M) : readCount pMask n=n.primeCounting := by
  rw [read_spec hn]
  change _=Nat.count Nat.Prime (n+1)
  apply count_congr_lt
  intro i hi
  simpa [pMask] using testBit_sieveW_ds (lo:=0) (S:=M) (by decide) i (by omega)

theorem step_any {p : ℕ} (hp : p.Prime) (x : ℕ) :
    (stage (p+1) x).card = (stage p x).card - ((stage p (x/p)).card - (p-1).primeCounting) := by
  have hsmall : p-1<p*p := by have := hp.two_le; nlinarith [Nat.sub_le p 1]
  by_cases h : p*p ≤ x
  · rw [stage_count_step hp h,stage_finished hsmall]
  · have hl : x/p<p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    have h1 : x < (p+1)*(p+1) := by nlinarith
    have ht : x/p < p*p := by omega
    rw [stage_finished h1,stage_finished (by omega : x<p*p),stage_finished ht,
      Nat.sub_eq_zero_of_le (Nat.monotone_primeCounting (by omega : x/p ≤ p-1)),Nat.sub_zero]

theorem count_spec {k : ℕ} (hk : k+6<19045) (n : ℕ) :
    count k n=(stage (lev k) n).card := by
  induction k generalizing n with
  | zero => exact Lehmer.base_correct n
  | succ k ih =>
    have hprev : k+6<19045 := by omega
    have ⟨hl,hg⟩ := next_info hprev
    have hp := cp_prime hprev
    rw [count]
    split_ifs with small finished
    · rw [prime_count small,stage_finished (by simpa [lev,pow_two] using finished)]
    · exact layer_count hk small
    · change _=(stage (cp k+1) n).card
      rw [ih hprev,ih hprev,Lehmer.skip_gap hl hg n,Lehmer.skip_gap hl hg (n/cp k),
        step_any hp,show (cp k-1).primeCounting=k+6 from rank_point hprev]

end OMA.SemiprimeSeven.Cube

namespace OMA.SemiprimeSeven.Cube
open Anchor Medium Indexed

def outer (s b e : ℕ) := sumB (fun j => RankBlock.value ((X/s)/point j)-j) 14 b e

def gate (s k b e v : ℕ) : Bool :=
  let y := X/s
  let a := lev k
  decide (k+6<19045 ∧ 2 ≤ a ∧ a ≤ 212992 ∧ 768 ≤ s*a ∧ y<a^3 ∧
    b=nibPi (a-1) ∧ e=nibPi y.sqrt ∧ count k y=v+outer s b e)

theorem gate_sound {s k b e v : ℕ} (hs : 2 ≤ s) (ok : gate s k b e v=true) :
    v=(X/s).primeCounting := by
  let y := X/s
  let a := lev k
  have hy : y ≤ X/2 := Nat.div_le_div_left hs (by decide)
  obtain ⟨hk,ha,hb,hsa,hyc,hlo,hhi,hv⟩ := of_decide_eq_true ok
  change count k y=v+outer s b e at hv
  have hout : outer s b e=pairSum Nat.primeCounting a y := by
    rw [outer,hlo,hhi,pairSum_range]
    apply sum_primes (by omega : 0<a) hb hy _ (fun q => (y/q).primeCounting-(q-1).primeCounting)
    intro j hj hl hu
    have hd : 768 ≤ s*point j := hsa.trans (Nat.mul_le_mul_left s hl)
    have eq : RankBlock.value (y/point j)=(y/point j).primeCounting := by
      simpa only [y,Nat.div_div_eq_div_mul] using RankBlock.verified_quotient hd
    rw [eq,rank_point hj]
  have hc : count k y=y.primeCounting+pairSum Nat.primeCounting a y :=
    (count_spec hk y).trans (stage_cube hyc)
  exact Nat.add_right_cancel ((congrArg (v+·) hout).symm.trans (hv.symm.trans hc))

end OMA.SemiprimeSeven.Cube

namespace OMA.SemiprimeSeven.Anchor
open Medium Indexed Finset OMA.S_oeis_a357741
set_option maxHeartbeats 0 in
def highData (i : ℕ) : ℕ := (if i < 67 then (if i < 33 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 980352831 else 665440534) else (if i < 3 then 408615772 else 296443471)) else (if i < 6 then (if i < 5 then 192702227 else 164361215) else (if i < 7 then 127328168 else 114543579))) else (if i < 12 then (if i < 10 then (if i < 9 then 95513794 else 76629480) else (if i < 11 then 71924195 else 60799350)) else (if i < 14 then (if i < 13 then 55154592 else 52716530) else (if i < 15 then 48448722 else 43230222)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 39048938 else 37834097) else (if i < 19 then 34614559 else 32763406)) else (if i < 22 then (if i < 21 then 31911988 else 29610336) else (if i < 23 then 28256656 else 26449254))) else (if i < 28 then (if i < 26 then (if i < 25 then 24378722 else 23463617) else (if i < 27 then 23031731 else 22216281)) else (if i < 30 then (if i < 29 then 21830002 else 21098132) else (if i < 31 then 18890192 else (if i < 32 then 18344048 else 17583206)))))) else (if i < 50 then (if i < 41 then (if i < 37 then (if i < 35 then (if i < 34 then 17343861 else 16240899) else (if i < 36 then 16037458 else 15457344)) else (if i < 39 then (if i < 38 then 14918800 else 14580874) else (if i < 40 then 14102506 else 13655295))) else (if i < 45 then (if i < 43 then (if i < 42 then 13512621 else 12842671) else (if i < 44 then 12717220 else 12473010)) else (if i < 47 then (if i < 46 then 12354635 else 11689794) else (if i < 48 then 11094762 else (if i < 49 then 10910030 else 10820296))))) else (if i < 58 then (if i < 54 then (if i < 52 then (if i < 51 then 10644507 else 10392339) else (if i < 53 then 10310829 else 9922644)) else (if i < 56 then (if i < 55 then 9703705 else 9494439) else (if i < 57 then 9294199 else 9229593))) else (if i < 62 then (if i < 60 then (if i < 59 then 9040854 else 8919140) else (if i < 61 then 8859801 else 8573982)) else (if i < 64 then (if i < 63 then 8204832 else 8105375) else (if i < 65 then 8056321 else (if i < 66 then 7960213 else 7642553))))))) else (if i < 101 then (if i < 84 then (if i < 75 then (if i < 71 then (if i < 69 then (if i < 68 then 7514209 else 7309775) else (if i < 70 then 7270220 else 7192509)) else (if i < 73 then (if i < 72 then 7079039 else 6933341) else (if i < 74 then 6828152 else 6726422))) else (if i < 79 then (if i < 77 then (if i < 76 then 6660232 else 6563220) else (if i < 78 then 6438674 else 6378160)) else (if i < 81 then (if i < 80 then 6260518 else 6119447) else (if i < 82 then 6092020 else (if i < 83 then 5958682 else 5932791))))) else (if i < 92 then (if i < 88 then (if i < 86 then (if i < 85 then 5856177 else 5806266) else (if i < 87 then 5733210 else 5638802)) else (if i < 90 then (if i < 89 then 5592624 else 5569826) else (if i < 91 then 5524916 else 5394272))) else (if i < 96 then (if i < 94 then (if i < 93 then 5310948 else 5270131) else (if i < 95 then 5190508 else 5151609)) else (if i < 98 then (if i < 97 then 5094341 else 4983835) else (if i < 99 then 4965884 else (if i < 100 then 4810272 else 4760629)))))) else (if i < 118 then (if i < 109 then (if i < 105 then (if i < 103 then (if i < 102 then 4679881 else 4632962) else (if i < 104 then 4586968 else 4571996)) else (if i < 107 then (if i < 106 then 4527239 else 4454731) else (if i < 108 then 4412199 else 4370486))) else (if i < 113 then (if i < 111 then (if i < 110 then 4356843 else 4316414) else (if i < 112 then 4276637 else 4250574)) else (if i < 115 then (if i < 114 then 4237554 else 4161629) else (if i < 116 then 4100577 else (if i < 117 then 4088519 else 4064699))))) else (if i < 126 then (if i < 122 then (if i < 120 then (if i < 119 then 4029605 else 3995082) else (if i < 121 then 3983736 else 3916770)) else (if i < 124 then (if i < 123 then 3894866 else 3862581) else (if i < 125 then 3820633 else 3769307))) else (if i < 130 then (if i < 128 then (if i < 127 then 3729291 else 3680539) else (if i < 129 then 3642402 else 3614513)) else (if i < 132 then (if i < 131 then 3586828 else 3568590) else (if i < 133 then 3532839 else (if i < 134 then 3506593 else 3489248))))))))
set_option maxHeartbeats 0 in
def observed (i : ℕ) := if i<135 then highData i else RankBlock.value (X/point i)
set_option maxHeartbeats 0 in
def anchorCompute := sumB (fun i => observed i-i) 15 0 (compactPi X.sqrt)

set_option maxHeartbeats 0 in
theorem anchor_numeral : anchorCompute=6381077155 := by decide +kernel
set_option maxHeartbeats 0 in
theorem high_gate : point 135 ≥ 768 := by decide +kernel

set_option maxHeartbeats 0 in
theorem anchor_sound (high : ∀ i < 135, highData i=(X/point i).primeCounting) :
    semiprimeIndex X=6381077155 := by
  rw [←anchor_numeral,anchorCompute,original_rank,pairSum_range,sumB_spec]
  have root : X.sqrt ≤ 212991 := Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide))
  have endCount := (Nat.monotone_primeCounting root).trans_eq last_count
  rw [compact_correct (by omega : X.sqrt < 262144),min_eq_left (by omega),
    ←window_sum 2 X.sqrt (by decide) root (fun p => (X/p).primeCounting-(p-1).primeCounting)]
  change ∑ j ∈ Ico 0 X.sqrt.primeCounting, _ = ∑ j ∈ Ico 0 X.sqrt.primeCounting, _
  apply sum_congr rfl
  intro i hi
  have hb : i<19045 := (mem_Ico.mp hi).2.trans_le endCount
  rw [rank_point hb, observed]
  split_ifs with h
  · rw [high i h]
  · have hp : 768 ≤ point i := by
      rcases lt_or_eq_of_le (show 135 ≤ i by omega) with lt|rfl
      · exact high_gate.trans (increasing hb 135 lt).le
      · exact high_gate
    rw [RankBlock.verified_quotient hp]

end OMA.SemiprimeSeven.Anchor

namespace OMA.SemiprimeSeven.Cube
open Anchor Indexed Medium
def cutK (i : ℕ) : ℕ := ((if (i/32)=0 then 0x780079007c007e007f00800081008300850088008a008d008e009100950096009b00a000a400a700ae00b700ba00c600d400d700ea00f50116013301670194 else (if (i/32)=1 then 0x5d005e005e005e005e005f0060006000600061006100630063006400650065006500670069006a006a006b006d006d006e0070007100720074007400770077 else (if (i/32)=2 then 0x51005100510052005200520053005300530054005500550056005600560056005600570057005700580058005900590059005a005a005b005b005c005c005d else (if (i/32)=3 then 0x48004800490049004a004a004a004a004a004a004b004b004b004b004b004b004b004b004c004c004d004d004d004d004d004d004d004e004f005000500051 else (if (i/32)=4 then 0x47004700480048004800480048 else 0))))) >>> (16*(i%32))) &&& 65535
def cutEnd (i : ℕ) : ℕ := ((if (i/32)=0 then 0x844085c08c808f009040928093e096609cb0a1c0a550ab10ad00b1a0b960bbd0c560cfa0d800dd20e7e0fab102611ea137b147d172c18f61e91239a2cd435ea else (if (i/32)=1 then 0x59d05a405c205dc05e105ec05fa05fc060f062106310649064e066406710676068106a806d906de06ef06fa07270732074d0768077c079807bc07c508070815 else (if (i/32)=2 then 0x48e0493049c049f04a804b504bb04be04c304cd04d104d504de04e204ee04f204fd0508050e051a05230527053105390546054f0557055a056c0574058f0598 else (if (i/32)=3 then 0x3e403eb03ee03f303f703fd03fe04060408040d041204150415041b042304240427042c043004330438043f0447044e044f0454045904620467047a047b0486 else (if (i/32)=4 then 0x3cb03ce03d203d703d903db03de else 0))))) >>> (16*(i%32))) &&& 65535
def row (i : ℕ) := gate (point i) (cutK i) (cutK i+6) (cutEnd i) (highData i)

theorem row_sound {i : ℕ} (hi : i < 135) (ok : row i=true) :
    highData i=(X/point i).primeCounting := gate_sound (entry (by omega : i < 19045)).2.1.two_le ok

end OMA.SemiprimeSeven.Cube

namespace OMA.SemiprimeSeven.Cube
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sevenStage : count 278 (Medium.X/7)=478126222 := by decide +kernel
end OMA.SemiprimeSeven.Cube

namespace OMA.SemiprimeSeven.Cube
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part0 : row 0=true := by decide +kernel
end OMA.SemiprimeSeven.Cube

namespace OMA.SemiprimeSeven.Cube
open Medium Indexed Anchor
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part1 : Wheel.allBlock row 1 1=true := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part3 : row 3=true := by
  change gate 7 278 284 (cutEnd 3) 296443471=true
  unfold gate
  dsimp only
  rw [sevenStage]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part25 : row 25=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part129 : row 129=true := by decide +kernel

end OMA.SemiprimeSeven.Cube

namespace OMA.SemiprimeSeven.Cube
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part4 : Wheel.allBlock row 1 4=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part6 : Wheel.allBlock row 1 6=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part8 : Wheel.allBlock row 1 8=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part10 : Wheel.allBlock row 1 10=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part12 : Wheel.allBlock row 3 12=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part20 : Wheel.allBlock row 2 20=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part24 : Wheel.allBlock row 0 24=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part26 : Wheel.allBlock row 3 26=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part34 : Wheel.allBlock row 3 34=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part42 : Wheel.allBlock row 3 42=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part50 : Wheel.allBlock row 3 50=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part58 : Wheel.allBlock row 3 58=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part66 : Wheel.allBlock row 3 66=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part74 : Wheel.allBlock row 3 74=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part82 : Wheel.allBlock row 3 82=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part90 : Wheel.allBlock row 3 90=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part98 : Wheel.allBlock row 3 98=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part106 : Wheel.allBlock row 3 106=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part114 : Wheel.allBlock row 3 114=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part122 : Wheel.allBlock row 2 122=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part126 : Wheel.allBlock row 1 126=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part128 : Wheel.allBlock row 0 128=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part130 : Wheel.allBlock row 2 130=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem part134 : Wheel.allBlock row 0 134=true := by decide +kernel
end OMA.SemiprimeSeven.Cube

/-! Residue marking adapts the A366274 wheel proof to arbitrary moduli invertible modulo 30, including prime squares. -/
namespace OMA.SemiprimeSeven.Band
open A357741Sieve
def i0 (a p u : ℕ) : ℕ := (p - a % p) * u % p

lemma dvd_i0 {a p u : ℕ} (hp : 0 < p) (hu : 30 * u % p = 1) :
    p ∣ a + 30 * i0 a p u := by
  rw [← ZMod.natCast_eq_zero_iff]
  have h1 : ((30 * u : ℕ) : ZMod p) = 1 := by
    rw [← ZMod.natCast_mod, hu, Nat.cast_one]
  have h2 : ((p - a % p : ℕ) : ZMod p) = - (a : ZMod p) := by
    rw [Nat.cast_sub (Nat.mod_lt a hp).le, ZMod.natCast_self, ZMod.natCast_mod]
    ring
  unfold i0
  push_cast [ZMod.natCast_mod] at h1 ⊢
  rw [h2]
  linear_combination (-(a : ZMod p)) * h1

lemma i0_lt {a p u : ℕ} (hp : 0 < p) : i0 a p u < p := Nat.mod_lt _ hp

lemma marked_of_dvd {a p u i : ℕ} (hp0 : 0 < p) (hu : 30 * u % p = 1)
    (hd : p ∣ a + 30 * i) : i0 a p u ≤ i ∧ p ∣ i - i0 a p u := by
  have h0 := dvd_i0 (a := a) hp0 hu
  have hcast : ((i : ℕ) : ZMod p) = ((i0 a p u : ℕ) : ZMod p) := by
    have e1 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have e2 := (ZMod.natCast_eq_zero_iff _ _).mpr h0
    have h1 : ((30 * u : ℕ) : ZMod p) = 1 := by
      rw [← ZMod.natCast_mod, hu, Nat.cast_one]
    push_cast at e1 e2 h1
    linear_combination (u : ZMod p) * e1 - (u : ZMod p) * e2 - ((i : ZMod p) - (i0 a p u : ZMod p)) * h1
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (i0_lt hp0)] at hcast
  rw [← hcast]
  exact ⟨Nat.mod_le _ _, Nat.dvd_sub_mod i⟩

lemma dvd_of_marked {a p u i : ℕ} (hp : 0 < p) (hu : 30 * u % p = 1)
    (h : i0 a p u ≤ i ∧ p ∣ i - i0 a p u) : p ∣ a + 30 * i := by
  have h0 := dvd_i0 (a := a) hp hu
  have e : a + 30 * i = (a + 30 * i0 a p u) + 30 * (i - i0 a p u) := by
    have := h.1; zify [this]; ring
  rw [e]
  exact dvd_add h0 (dvd_mul_of_dvd_right h.2 _)


def digit30 (r : ℕ) : ℕ := (0x200000068000580e0002e09800088000003a0 >>> (5*r)) &&& 31

def inv (p : ℕ) := (1+digit30 (p%30)*p)/30

theorem inv_spec {p : ℕ} (hp : 1<p) (hc : p.Coprime 30) : 30*inv p % p = 1 := by
  have hc' : (p%30).Coprime 30 := by
    change (p%30).gcd 30 = 1
    rwa [←Nat.gcd_rec,Nat.gcd_comm]
  have fn : ∀ r : Fin 30, r.val.Coprime 30 → (1+digit30 r*r)%30=0 := by decide +kernel
  have hmod := fn ⟨p%30,Nat.mod_lt _ (by decide)⟩ hc'
  have hd : 30 ∣ 1+digit30 (p%30)*p := by
    rw [Nat.dvd_iff_mod_eq_zero]
    simpa only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod] using hmod
  rw [inv,Nat.mul_div_cancel' hd,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hp]

def hits (a S p : ℕ) :=
  let j := i0 a p (inv p)
  if S ≤ j then 0 else if S-j ≤ p then 1<<<j else
    (multMask p (tB S p) <<< j) &&& (2^S-1)

theorem hits_bound (a S p : ℕ) : hits a S p < 2^S := by
  dsimp only [hits]
  split_ifs with h h'
  · exact Nat.two_pow_pos _
  · rw [Nat.shiftLeft_eq,one_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem hits_spec {a S p i : ℕ} (hp : 1<p) (hc : p.Coprime 30) (hi : i<S) :
    (hits a S p).testBit i = true ↔ p ∣ a+30*i := by
  let j := i0 a p (inv p)
  have hp0 : 0<p := by omega
  have he : p∣a+30*i ↔ j ≤ i ∧ p∣i-j :=
    ⟨marked_of_dvd hp0 (inv_spec hp hc),dvd_of_marked hp0 (inv_spec hp hc)⟩
  rw [he]
  change (if S≤j then 0 else if S-j≤p then 1<<<j else
    (multMask p (tB S p) <<< j) &&& (2^S-1)).testBit i = true ↔ _
  split_ifs with hj h
  · simp; omega
  · rw [Nat.testBit_shiftLeft]
    simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro ⟨hl,hz⟩
      exact ⟨hl,hz ▸ dvd_zero _⟩
    · rintro ⟨hl,hd⟩
      exact ⟨hl,Nat.eq_zero_of_dvd_of_lt hd (by omega)⟩
  · rw [Nat.and_two_pow_sub_one_eq_mod,Nat.testBit_mod_two_pow,
      decide_eq_true hi,Bool.true_and,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,testBit_multMask hp0]
    have hu := lt_mul_two_pow_tB (S:=S) hp0
    simp [show i-j < p*2^tB S p by omega]
end OMA.SemiprimeSeven.Band

namespace OMA.SemiprimeSeven.Band

def weight (n p : ℕ) : ℕ := if p ∣ n then (if p*p ∣ n then 2 else 1) else 0
def score (n : ℕ) (ps : List ℕ) := (ps.map (weight n)).sum

def mark (a S acc p : ℕ) : ℕ :=
  let m := hits a S p
  acc ||| m ||| (((acc &&& m) ||| hits a S (p*p)) <<< S)

def mergeSets (S a b : ℕ) : ℕ := a ||| b ||| (((a &&& b) % 2^S) <<< S)

def Rep (S i z k : ℕ) : Prop :=
  (z.testBit i = true ↔ 0 < k) ∧ (z.testBit (S+i) = true ↔ 1 < k)

theorem rep_zero {S i : ℕ} : Rep S i 0 0 := by simp [Rep]

theorem rep_mark {a S i z k p : ℕ} (h : Rep S i z k) (hi : i < S)
    (hp : 1 < p) (hc : p.Coprime 30) :
    Rep S i (mark a S z p) (k+weight (a+30*i) p) := by
  have hs : (hits a S p).testBit (S+i) = false := Nat.testBit_lt_two_pow
    ((hits_bound a S p).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
  have hpp : 1 < p*p := by nlinarith
  have hd : p*p ∣ a+30*i → p ∣ a+30*i := (dvd_mul_right p p).trans
  have hm := hits_spec (a:=a) hp hc hi
  have hq := hits_spec (a:=a) hpp (hc.mul_left hc) hi
  rcases h with ⟨lo,hi'⟩
  simp only [Rep,mark,Nat.testBit_lor,Nat.testBit_shiftLeft,Nat.testBit_land,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,hs,Bool.false_eq_true,
    or_false,show ¬S ≤ i by omega,show S ≤ S+i by omega,
    Nat.add_sub_cancel_left,true_and,false_and,lo,hi',hm,hq]
  unfold weight
  split_ifs <;> grind

theorem rep_merge {S i a b k l : ℕ} (ha : Rep S i a k) (hb : Rep S i b l) (hi : i < S) :
    Rep S i (mergeSets S a b) (k+l) := by
  rcases ha with ⟨la,ha⟩
  rcases hb with ⟨lb,hb⟩
  simp only [Rep,mergeSets,Nat.testBit_lor,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,
    Nat.testBit_land,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    show ¬S ≤ i by omega,show S ≤ S+i by omega,Nat.add_sub_cancel_left,
    hi,true_and,false_and,or_false,la,lb,ha,hb]
  omega

def goodList (ps : List ℕ) := ∀ p ∈ ps, 1 < p ∧ p.Coprime 30

theorem fold_mark {a S i : ℕ} (ps : List ℕ) (hi : i < S) (hs : goodList ps)
    {acc k : ℕ} (h : Rep S i acc k) :
    Rep S i (ps.foldl (mark a S) acc) (k+score (a+30*i) ps) := by
  induction ps generalizing acc k with
  | nil => simpa [score] using h
  | cons p tl ih =>
    have ⟨hp,hc⟩ := hs p List.mem_cons_self
    have hh := ih (fun q hq => hs q (List.mem_cons_of_mem p hq)) (rep_mark (a:=a) h hi hp hc)
    simpa only [List.foldl_cons,score,List.map_cons,List.sum_cons,Nat.add_assoc] using hh

def aggregate (a S : ℕ) (groups : List (List ℕ)) : ℕ :=
  groups.foldl (fun z ps => mergeSets S z (ps.foldl (mark a S) 0)) 0

theorem aggregate_spec {a S i : ℕ} (groups : List (List ℕ)) (hi : i < S)
    (hs : goodList groups.flatten) :
    Rep S i (aggregate a S groups) (score (a+30*i) groups.flatten) := by
  have loop (gs : List (List ℕ)) (ok : goodList gs.flatten) (acc k : ℕ) (h : Rep S i acc k) :
      Rep S i (gs.foldl (fun z ps => mergeSets S z (ps.foldl (mark a S) 0)) acc)
        (k+score (a+30*i) gs.flatten) := by
    induction gs generalizing acc k with
    | nil => simpa [score] using h
    | cons row gs ih =>
      have hrow : goodList row := fun p hp => ok p (by simp [hp])
      have htail : goodList gs.flatten := fun p hp => ok p (by simp [hp])
      have hr := fold_mark (a:=a) row hi hrow rep_zero
      simp only [Nat.zero_add] at hr
      have hm := ih htail _ _ (rep_merge h hr hi)
      simpa only [List.foldl_cons,List.flatten_cons,score,List.map_append,List.sum_append,
        Nat.add_assoc] using hm
  simpa only [aggregate,Nat.zero_add] using loop groups hs 0 0 rep_zero


theorem weight_zero {n p : ℕ} : weight n p=0 ↔ ¬ p∣n := by
  unfold weight
  split_ifs <;> simp_all

theorem weight_one {n p : ℕ} : weight n p=1 ↔ p∣n ∧ ¬ p*p∣n := by
  unfold weight
  split_ifs <;> simp_all

theorem score_zero {n : ℕ} (ps : List ℕ) : score n ps=0 ↔ ∀ p ∈ ps, ¬ p∣n := by
  induction ps with
  | nil => simp [score]
  | cons p ps ih =>
    rw [show score n (p::ps)=weight n p+score n ps by rfl,Nat.add_eq_zero_iff,
      weight_zero,ih]
    simp

theorem score_one {n : ℕ} (ps : List ℕ) (nodup : ps.Nodup) :
    score n ps=1 ↔ ∃ p ∈ ps, p∣n ∧ ¬ p*p∣n ∧ ∀ q ∈ ps, q∣n → q=p := by
  induction ps with
  | nil => simp [score]
  | cons b ps ih =>
    have ⟨hb,hn⟩ := List.nodup_cons.mp nodup
    rw [show score n (b::ps)=weight n b+score n ps by rfl]
    constructor
    · intro he
      by_cases h : weight n b=0
      · have ⟨p,hp,hd,hs,hu⟩ := (ih hn).mp (by omega)
        refine ⟨p,List.mem_cons_of_mem _ hp,hd,hs,?_⟩
        intro q hq hqd
        rcases List.mem_cons.mp hq with rfl|hq
        · exact False.elim (weight_zero.mp h hqd)
        · exact hu q hq hqd
      · have ⟨hd,hs⟩ := weight_one.mp (show weight n b=1 by omega)
        have hz := (score_zero ps).mp (show score n ps=0 by omega)
        refine ⟨b,List.mem_cons_self,hd,hs,?_⟩
        intro q hq hqd
        rcases List.mem_cons.mp hq with hq|hq
        · exact hq
        · exact False.elim (hz q hq hqd)
    · rintro ⟨p,hp,hd,hs,hu⟩
      rcases List.mem_cons.mp hp with rfl|hp
      · have hw := weight_one.mpr ⟨hd,hs⟩
        have hz := (score_zero ps).mpr (fun q hq hqd => hb ((hu q (List.mem_cons_of_mem _ hq) hqd) ▸ hq))
        omega
      · have hne : b≠p := fun e => hb (e ▸ hp)
        have hw := weight_zero.mpr (fun h => hne (hu _ List.mem_cons_self h))
        have hz := (ih hn).mpr ⟨p,hp,hd,hs,fun q hq => hu q (List.mem_cons_of_mem _ hq)⟩
        omega

end OMA.SemiprimeSeven.Band

namespace OMA.SemiprimeSeven.Band
open OMA.S_oeis_a357741 Medium

def legs : Finset ℕ := {1,2,3,5}
def residues : Finset ℕ := (Finset.range 30).filter (fun r => r.Coprime 30)
def rows : Finset (ℕ × ℕ) := legs ×ˢ residues

def first (d r : ℕ) : ℕ :=
  let b := X/d
  (b/30)*30+r+(if r ≤ b%30 then 30 else 0)

def value (w : ℕ × ℕ) (j : ℕ) : ℕ := w.1*(first w.1 w.2+30*j)
def length (w : ℕ × ℕ) (x : ℕ) : ℕ :=
  if x/w.1 < first w.1 w.2 then 0 else (x/w.1-first w.1 w.2)/30+1

def localGood (w : ℕ × ℕ) (j : ℕ) : Prop :=
  let m := first w.1 w.2+30*j
  if w.1=1 then IsSemiprime m else m.Prime

theorem leg_info {d : ℕ} (hd : d∈legs) : 0 < d ∧ d∣30 ∧ (d=1 ∨ d.Prime) := by
  simp only [legs,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> decide

theorem first_props {d r : ℕ} (hr : r < 30) :
    X/d < first d r ∧ first d r % 30 = r := by dsimp only [first]; split_ifs <;> omega

theorem first_min {d r m : ℕ} (hr : r < 30) (hm : X/d < m) (hrem : m%30=r) :
    ∃ j, m=first d r+30*j := by
  refine ⟨(m-first d r)/30,?_⟩
  dsimp only [first]
  split_ifs <;> omega

theorem length_spec {w : ℕ × ℕ} (hw : w∈rows) (x j : ℕ) :
    j < length w x ↔ value w j ≤ x := by
  have hp := (leg_info (Finset.mem_product.mp hw).1).1
  unfold value length
  rw [Nat.mul_comm w.1, ← Nat.le_div_iff_mul_le hp]
  split_ifs <;> omega

theorem value_gt {w : ℕ × ℕ} (hw : w∈rows) (j : ℕ) : X < value w j := by
  obtain ⟨hd,hr⟩ := Finset.mem_product.mp hw
  have hp := (leg_info hd).1
  have hf := (first_props (d:=w.1) (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)).1
  unfold value
  rw [Nat.mul_comm w.1,← Nat.div_lt_iff_lt_mul hp]
  omega

theorem coprime_class {d r j : ℕ} (hr : r∈residues) :
    (first d r+30*j).Coprime 30 := by
  obtain ⟨h0,h1⟩ := Finset.mem_filter.mp hr
  have he := (first_props (d:=d) (Finset.mem_range.mp h0)).2
  change (first d r+30*j).gcd 30 = 1
  rw [Nat.gcd_comm,Nat.gcd_rec,show (first d r+30*j)%30=r by omega]
  exact h1

theorem leg_gcd {w : ℕ × ℕ} (hw : w∈rows) (j : ℕ) : (value w j).gcd 30 = w.1 := by
  obtain ⟨hd,hr⟩ := Finset.mem_product.mp hw
  obtain ⟨hp,hdvd,_⟩ := leg_info hd
  obtain ⟨k,hk⟩ := hdvd
  have hco := coprime_class (d:=w.1) (j:=j) hr
  have ck := hco.coprime_dvd_right (show k∣30 from ⟨w.1,by rw [hk,Nat.mul_comm]⟩)
  unfold value
  conv_lhs => arg 2; rw [hk]
  rw [Nat.gcd_mul_left,show (first w.1 w.2+30*j).gcd k = 1 from ck,Nat.mul_one]

theorem row_injective {u v : ℕ × ℕ} (hu : u∈rows) (hv : v∈rows) {i j : ℕ}
    (he : value u i=value v j) : u=v ∧ i=j := by
  have hd := (leg_gcd hu i).symm.trans ((congrArg (fun n : ℕ => n.gcd 30) he).trans (leg_gcd hv j))
  obtain ⟨d,r⟩ := u
  obtain ⟨e,s⟩ := v
  change d=e at hd
  subst e
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp hu
  obtain ⟨_,h3⟩ := Finset.mem_product.mp hv
  have hp := (leg_info h1).1
  change d*_=d*_ at he
  have hm := Nat.eq_of_mul_eq_mul_left hp he
  change first d r+30*i=first d s+30*j at hm
  change r ∈ residues at h2
  change s ∈ residues at h3
  have hr := (first_props (d:=d) (Finset.mem_range.mp (Finset.mem_filter.mp h2).1)).2
  have hs := (first_props (d:=d) (Finset.mem_range.mp (Finset.mem_filter.mp h3).1)).2
  have hrs : r=s := by omega
  subst s
  exact ⟨rfl,by omega⟩

theorem prime_coprime30 {p : ℕ} (hp : p.Prime) (hbig : 5 < p) : p.Coprime 30 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  change p∣2*3*5 at hd
  rcases hp.dvd_mul.mp hd with h|h
  · rcases hp.dvd_mul.mp h with h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
  · have := Nat.le_of_dvd (by decide) h
    omega

theorem prime_leg {p : ℕ} (hp : p.Prime) (h : p ≤ 5) : p∈legs := by
  interval_cases p <;> first | decide | norm_num at hp

theorem split_semiprime {n : ℕ} (hn : X < n) (hp : IsSemiprime n) :
    ∃ d m, d∈legs ∧ X/d < m ∧ m.Coprime 30 ∧ n=d*m ∧ (if d=1 then IsSemiprime m else m.Prime) := by
  obtain ⟨p,q,pp,pq,rfl⟩ := hp
  have big : 25 < p*q := (by decide : 25 < X).trans hn
  have smallCase {a b : ℕ} (pa : a.Prime) (pb : b.Prime) (ha : a ≤ 5) (hb : 25 < a*b)
      (hx : X < a*b) : a∈legs ∧ X/a < b ∧ b.Coprime 30 := by
    have hgt : 5 < b := by
      by_contra! h
      have := Nat.mul_le_mul ha h
      omega
    exact ⟨prime_leg pa ha,(Nat.div_lt_iff_lt_mul pa.pos).mpr (by rwa [Nat.mul_comm]),
      prime_coprime30 pb hgt⟩
  by_cases hs : p ≤ 5
  · obtain ⟨hl,hx,hc⟩ := smallCase pp pq hs big hn
    exact ⟨p,q,hl,hx,hc,rfl,by simpa [pp.ne_one]⟩
  by_cases ht : q ≤ 5
  · have ⟨hl,hx,hc⟩ := smallCase pq pp ht (by rwa [Nat.mul_comm]) (by rwa [Nat.mul_comm])
    exact ⟨q,p,hl,hx,hc,Nat.mul_comm _ _,by simpa [pq.ne_one]⟩
  · exact ⟨1,p*q,by decide,by simpa using hn,
      (prime_coprime30 pp (by omega)).mul_left (prime_coprime30 pq (by omega)),
      by simp,by simpa using (show IsSemiprime (p*q) from ⟨p,q,pp,pq,rfl⟩)⟩


theorem represented {n : ℕ} (hn : X < n) :
    IsSemiprime n ↔ ∃ w ∈ rows, ∃ j, localGood w j ∧ value w j = n := by
  constructor
  · intro hp
    obtain ⟨d,m,hd,hl,hc,he,good⟩ := split_semiprime hn hp
    let r := m%30
    have hr : r ∈ residues := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
      change (m%30).gcd 30 = 1
      rwa [← Nat.gcd_rec,Nat.gcd_comm]
    obtain ⟨j,hj⟩ := first_min (Nat.mod_lt m (by decide : 0<30)) hl (rfl : m%30=r)
    refine ⟨(d,r),Finset.mem_product.mpr ⟨hd,hr⟩,j,?_,?_⟩
    · change (if d=1 then IsSemiprime (first d r+30*j) else Nat.Prime (first d r+30*j))
      rwa [← hj]
    · exact (congrArg (d*·) hj.symm).trans he.symm
  · rintro ⟨⟨d,r⟩,hw,j,hg,rfl⟩
    change (if d=1 then IsSemiprime _ else Nat.Prime _) at hg
    obtain ⟨_,_,he|hp⟩ := leg_info (Finset.mem_product.mp hw).1
    · change d=1 at he
      subst d
      simpa [value] using hg
    · have hh := hp.ne_one
      rw [if_neg hh] at hg
      exact ⟨d,_,hp,hg,rfl⟩

open Classical in
theorem interval_rank {x : ℕ} (hx : X ≤ x) :
    semiprimeIndex x = semiprimeIndex X +
      ∑ w ∈ rows, Nat.count (localGood w) (length w x) := by
  classical
  let A := (Finset.range (x+1)).filter IsSemiprime
  let B := (Finset.range (X+1)).filter IsSemiprime
  let good := fun w => (Finset.range (length w x)).filter (localGood w)
  let val := fun u : (Σ _ : (ℕ × ℕ), ℕ) => value u.1 u.2
  have hsub : B ⊆ A := Finset.filter_subset_filter _ (Finset.range_mono (by omega))
  have he : A \ B = (rows.sigma good).image val := by
    ext n
    simp only [A,B,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_range,
      Finset.mem_image,Finset.mem_sigma,good]
    constructor
    · rintro ⟨⟨hu,hp⟩,hl⟩
      have hgt : X < n := by by_contra! h; exact hl ⟨by omega,hp⟩
      obtain ⟨w,hw,j,hh,eq⟩ := (represented hgt).mp hp
      exact ⟨⟨w,j⟩,⟨hw,(length_spec hw x j).mpr (eq ▸ (by omega : n≤x)),hh⟩,eq⟩
    · rintro ⟨⟨w,j⟩,⟨hw,hj,hh⟩,rfl⟩
      have hgt := value_gt hw j
      have hp := (represented hgt).mpr ⟨w,hw,j,hh,rfl⟩
      have hu := (length_spec hw x j).mp hj
      change X < value w j at hgt
      change value w j ≤ x at hu
      change (value w j<x+1 ∧ IsSemiprime (value w j)) ∧ ¬(value w j<X+1 ∧ IsSemiprime (value w j))
      exact ⟨⟨by omega,hp⟩,by omega⟩
  have hinj : Set.InjOn val ↑(rows.sigma good) := by
    rintro ⟨w,j⟩ hu ⟨v,k⟩ hv eq
    obtain ⟨rfl,rfl⟩ := row_injective (Finset.mem_sigma.mp hu).1 (Finset.mem_sigma.mp hv).1 eq
    rfl
  have hcard := congrArg Finset.card he
  rw [Finset.card_sdiff_of_subset hsub,Finset.card_image_iff.mpr hinj,Finset.card_sigma] at hcard
  simp only [good,← Nat.count_eq_card_filter_range] at hcard
  rw [rank_as_filter,rank_as_filter]
  change A.card=B.card+_
  have := Finset.card_le_card hsub
  omega

end OMA.SemiprimeSeven.Band

namespace OMA.SemiprimeSeven.Band
open OMA.S_oeis_a357741 A357741Sieve Anchor

def bandPrimes (B : ℕ) := primeList.filter (fun p => decide (7 ≤ p ∧ p ≤ B))

theorem bandPrimes_mem {p B : ℕ} (hb : B ≤ 212991) :
    p ∈ bandPrimes B ↔ p.Prime ∧ 7 ≤ p ∧ p ≤ B := by
  simp only [bandPrimes,List.mem_filter,decide_eq_true_eq,list_span.mem]
  constructor
  · rintro ⟨⟨hp,_,_⟩,hl,hu⟩; exact ⟨hp,hl,hu⟩
  · rintro ⟨hp,hl,hu⟩; exact ⟨⟨hp,by omega,by omega⟩,hl,hu⟩

theorem bandPrimes_nodup (B : ℕ) : (bandPrimes B).Nodup :=
  (list_span.ordered.filter _).imp (fun h => Nat.ne_of_lt h)

theorem small_excluded {p n : ℕ} (hc : n.Coprime 30) (hp : p.Prime) (hd : p∣n) : 7 ≤ p := by
  by_contra! h
  have pp : p ∣ 30 := (by decide : ∀ i : Fin 7, i.val.Prime → i.val ∣ 30) ⟨p,h⟩ hp
  have h1 := Nat.dvd_gcd hd pp
  rw [show n.gcd 30=1 from hc] at h1
  exact hp.not_dvd_one h1

theorem score_iff {B n : ℕ} (hb : B ≤ 212991) (hc : n.Coprime 30) :
    score n (bandPrimes B)=1 ↔ oneSmall B n := by
  rw [score_one _ (bandPrimes_nodup B)]
  constructor
  · rintro ⟨p,hm,hd,hs,hu⟩
    obtain ⟨hp,_,hle⟩ := (bandPrimes_mem hb).mp hm
    exact ⟨p,hle,hp,hd,hs,fun q hq qp qd =>
      hu q ((bandPrimes_mem hb).mpr ⟨qp,small_excluded hc qp qd,hq⟩) qd⟩
  · rintro ⟨p,hle,hp,hd,hs,hu⟩
    refine ⟨p,(bandPrimes_mem hb).mpr ⟨hp,small_excluded hc hp hd,hle⟩,hd,hs,?_⟩
    intro q hq
    obtain ⟨qp,_,qb⟩ := (bandPrimes_mem hb).mp hq
    exact hu q qb qp

theorem prime_iff_clear {B n : ℕ} (hb : B ≤ 212991) (hc : n.Coprime 30)
    (hn : B < n) (hbig : 1 < n) (hroot : n < (B+1)^2) :
    (∀ p ∈ bandPrimes B, ¬ p∣n) ↔ n.Prime := by
  constructor
  · intro h
    by_contra hnp
    have hp := Nat.minFac_prime (by omega : n≠1)
    have hd := Nat.minFac_dvd n
    have hs := Nat.minFac_sq_le_self (by omega : 0<n) hnp
    have hle : n.minFac ≤ B := by
      by_contra! hgt
      have := Nat.pow_le_pow_left (show B+1 ≤ n.minFac by omega) 2
      omega
    exact h n.minFac ((bandPrimes_mem hb).mpr ⟨hp,small_excluded hc hp hd,hle⟩) hd
  · intro h p hm hd
    obtain ⟨hp,_,hle⟩ := (bandPrimes_mem hb).mp hm
    have := (Nat.prime_dvd_prime_iff_eq hp h).mp hd
    omega

def once (a S : ℕ) (groups : List (List ℕ)) : ℕ :=
  let acc := aggregate a S groups
  clear (acc % 2^S) (acc >>> S)

theorem once_spec {a S i : ℕ} (groups : List (List ℕ)) (hi : i < S) (ok : goodList groups.flatten) :
    (once a S groups).testBit i=true ↔ score (a+30*i) groups.flatten=1 := by
  have ⟨lo,high⟩ := aggregate_spec (a:=a) groups hi ok
  simp only [once,testBit_clear,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,
    Nat.testBit_shiftRight,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    lo]
  change (0 < _ ∧ ¬ ((aggregate a S groups).testBit (S+i)=true)) ↔ _
  rw [high]
  omega

def unionHits (a S : ℕ) (ps : List ℕ) : ℕ := ps.foldl (fun z p => z ||| hits a S p) 0

theorem unionHits_spec {a S i : ℕ} (ps : List ℕ) (hi : i<S) (ok : goodList ps) :
    (unionHits a S ps).testBit i=true ↔ ∃ p ∈ ps, p∣a+30*i := by
  have loop (qs : List ℕ) (hs : goodList qs) (acc : ℕ) :
      (qs.foldl (fun z p => z ||| hits a S p) acc).testBit i = true ↔
        acc.testBit i=true ∨ ∃ p ∈ qs, p∣a+30*i := by
    induction qs generalizing acc with
    | nil => simp
    | cons p qs ih =>
      have ⟨hp,hc⟩ := hs p List.mem_cons_self
      rw [List.foldl_cons,ih (fun q hq => hs q (List.mem_cons_of_mem _ hq)),
        Nat.testBit_lor,Bool.or_eq_true,hits_spec hp hc hi]
      simp only [List.mem_cons,exists_eq_or_imp]
      tauto
  simpa only [unionHits,Nat.zero_testBit,Bool.false_eq_true,false_or] using loop ps ok 0

end OMA.SemiprimeSeven.Band

namespace OMA.SemiprimeSeven.Band
open OMA.S_oeis_a357741 A357741Sieve Anchor Medium

def group : ℕ → List ℕ → List (List ℕ)
  | 0, xs => [xs]
  | k+1, xs => if xs.isEmpty then [] else xs.take 128 :: group k (xs.drop 128)

theorem group_flatten (k : ℕ) (xs : List ℕ) : (group k xs).flatten=xs := by
  induction k generalizing xs with
  | zero => simp [group]
  | succ k ih =>
    rw [group]
    split_ifs with h
    · simp_all
    · simp [ih]

def groups (B : ℕ) := group 160 (bandPrimes B)

theorem groups_ok {B : ℕ} (hb : B ≤ 212991) : goodList (groups B).flatten := by
  rw [groups,group_flatten]
  intro p hp
  obtain ⟨pr,hl,hu⟩ := (bandPrimes_mem hb).mp hp
  exact ⟨by omega,prime_coprime30 pr (by omega)⟩

def bitmapUnion (f : ℕ → ℕ) (xs : List ℕ) : ℕ := xs.foldr (fun p z => f p ||| z) 0

theorem bitmapUnion_spec (f : ℕ → ℕ) (xs : List ℕ) (i : ℕ) :
    (bitmapUnion f xs).testBit i=true ↔ ∃ p ∈ xs, (f p).testBit i=true := by
  induction xs with
  | nil => simp [bitmapUnion]
  | cons p ps ih =>
    change ((f p) ||| bitmapUnion f ps).testBit i = true ↔ _
    rw [Nat.testBit_lor,Bool.or_eq_true,ih]
    simp

def slot (a S t : ℕ) : ℕ :=
  if a ≤ t ∧ (t-a)%30=0 ∧ (t-a)/30 < S then 1 <<< ((t-a)/30) else 0

theorem slot_spec {a S t i : ℕ} (hi : i < S) :
    (slot a S t).testBit i=true ↔ a+30*i=t := by
  by_cases he : a+30*i=t
  · have hd : (t-a)/30=i := by omega
    simp [slot,he,show a≤t by omega,show (t-a)%30=0 by omega,hd,hi]
  · simp only [slot,he,iff_false]
    split_ifs with h
    · rw [Nat.testBit_shiftLeft]
      simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero]
      omega
    · simp

def Bmax : ℕ := 211459

def narrow := primeList.filter (fun p => decide (X/Bmax ≤ p ∧ p ≤ Bmax))

theorem narrow_mem {p : ℕ} : p ∈ narrow ↔ p.Prime ∧ X/Bmax ≤ p ∧ p ≤ Bmax := by
  rw [narrow,List.mem_filter,list_span.mem,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp,_,_⟩,hl,hu⟩; exact ⟨hp,hl,hu⟩
  · rintro ⟨hp,hl,hu⟩; exact ⟨⟨hp,hp.two_le,hu.trans (by decide)⟩,hl,hu⟩

def bothSmall (a S : ℕ) := bitmapUnion (fun p => bitmapUnion (fun q => slot a S (p*q)) narrow) narrow

theorem bothSmall_spec {a S i : ℕ} (hi : i < S) :
    (bothSmall a S).testBit i=true ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ X/Bmax ≤ p ∧ p ≤ q ∧ q ≤ Bmax ∧ a+30*i=p*q := by
  simp only [bothSmall,bitmapUnion_spec,narrow_mem,slot_spec hi]
  constructor
  · rintro ⟨p,⟨hp,hl,hu⟩,q,⟨hq,hl',hu'⟩,he⟩
    rcases le_total p q with h|h
    · exact ⟨p,q,hp,hq,hl,h,hu',he⟩
    · exact ⟨q,p,hq,hp,hl',h,hu,he.trans (Nat.mul_comm _ _)⟩
  · rintro ⟨p,q,hp,hq,hl,hpq,hu,he⟩
    exact ⟨p,⟨hp,hl,hpq.trans hu⟩,q,⟨hq,hl.trans hpq,hu⟩,he⟩

def semimask (a S : ℕ) := once a S (groups Bmax) ||| bothSmall a S

theorem semimask_spec {a S i : ℕ} (hi : i<S) (hc : (a+30*i).Coprime 30)
    (hl : X ≤ a+30*i) (hu : a+30*i ≤ 44714948774) :
    (semimask a S).testBit i=true ↔ IsSemiprime (a+30*i) := by
  have hx : Bmax < X := by decide
  have hy : 44714948774 < (Bmax+1)^2 := by decide
  rw [semimask,Nat.testBit_lor,Bool.or_eq_true,once_spec _ hi (groups_ok (by decide)),
    groups,group_flatten,score_iff (by decide) hc,bothSmall_spec hi]
  exact (band_semiprime (hx.trans_le hl) hl (hu.trans_lt hy)).symm

def primeMask (a S B : ℕ) := clear (2^S-1) (unionHits a S (bandPrimes B))

theorem primeMask_spec {a S B i : ℕ} (hi : i<S) (hb : B ≤ 212991) (hc : (a+30*i).Coprime 30)
    (h0 : 1 < a+30*i) (hl : B < a+30*i) (hu : a+30*i < (B+1)^2) :
    (primeMask a S B).testBit i=true ↔ (a+30*i).Prime := by
  have ok : goodList (bandPrimes B) := by simpa [groups,group_flatten] using groups_ok hb
  simp only [primeMask,testBit_clear,Nat.testBit_two_pow_sub_one,decide_eq_true hi,Bool.true_and,
    Bool.not_eq_true',Bool.eq_false_iff]
  change (¬ ((unionHits a S (bandPrimes B)).testBit i=true)) ↔ _
  rw [unionHits_spec _ hi ok, ← prime_iff_clear hb hc hl h0 hu]
  push Not
  rfl

end OMA.SemiprimeSeven.Band

namespace OMA.SemiprimeSeven.Band
open A357741Sieve Medium
def Y := 44714948774
def bound (d : ℕ) := if d=1 then Bmax else if d=2 then 149524 else if d=3 then 122085 else 94567

theorem bound_spec {d : ℕ} (hd : d∈legs) :
    bound d ≤ 212991 ∧ 1 < X/d ∧ bound d < X/d ∧ Y/d < (bound d+1)^2 := by
  simp only [legs,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> decide

def rowMask (w : ℕ × ℕ) (off S : ℕ) :=
  let a := first w.1 w.2+30*off
  if w.1=1 then semimask a S else primeMask a S (bound w.1)

theorem rowMask_spec {w : ℕ × ℕ} (hw : w∈rows) {off S i : ℕ} (hi : i<S)
    (hu : value w (off+i) ≤ Y) : (rowMask w off S).testBit i=true ↔ localGood w (off+i) := by
  obtain ⟨hd,hr⟩ := Finset.mem_product.mp hw
  have hpos := (leg_info hd).1
  obtain ⟨hb,h1,hb',hroot⟩ := bound_spec hd
  have hfirst := (first_props (d:=w.1) (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)).1
  let n := first w.1 w.2+30*(off+i)
  have hc : n.Coprime 30 := coprime_class hr
  have hs : X/w.1 < n := by dsimp [n]; omega
  have hlow : bound w.1 < n := hb'.trans hs
  have he : first w.1 w.2+30*off+30*i=n := by dsimp [n]; omega
  have hup : n ≤ Y/w.1 := (Nat.le_div_iff_mul_le hpos).mpr (by simpa [n,value,Nat.mul_comm] using hu)
  rw [rowMask,localGood]
  split_ifs with h
  · have hh := semimask_spec (a:=first w.1 w.2+30*off) hi
      (he ▸ hc) (he ▸ (by simpa [h] using hs.le : X ≤ n))
      (he ▸ (by simpa [h,Y] using hup : n ≤ 44714948774))
    rwa [he] at hh
  · have hh := primeMask_spec (a:=first w.1 w.2+30*off) hi hb (he ▸ hc) (he ▸ h1.trans hs)
      (he ▸ hlow) (he ▸ hup.trans_lt hroot)
    rwa [he] at hh

def blocks (w : ℕ × ℕ) := (length w Y + 31)/32
def totalMask (w : ℕ × ℕ) := rowMask w 0 (blocks w*32)
def rowCount (w : ℕ × ℕ) (x : ℕ) :=
  Vector.tabPrefix (totalMask w) (Vector.buffer (blocks w) (totalMask w)) (length w x)

theorem blocks_bound : ∀ w ∈ rows, blocks w*32 < 2^32 := by decide +kernel

open Classical in
theorem rowCount_spec {w : ℕ × ℕ} (hw : w∈rows) {x : ℕ} (hx : x ≤ Y) :
    rowCount w x = Nat.count (localGood w) (length w x) := by
  have hl : length w x ≤ length w Y := by
    by_contra! h
    exact (lt_irrefl _) ((length_spec hw Y _).mpr (((length_spec hw x _).mp h).trans hx))
  have hsz : length w Y ≤ blocks w*32 := by dsimp [blocks]; omega
  rw [rowCount,Vector.buffer_prefix _ _ _ (blocks_bound w hw) (hl.trans hsz)]
  apply count_congr_lt
  intro i hi
  have hu := ((length_spec hw x i).mp hi).trans hx
  simpa [totalMask] using rowMask_spec (off:=0) hw (hi.trans_le (hl.trans hsz)) (by simpa using hu)

end OMA.SemiprimeSeven.Band

namespace OMA.SemiprimeSeven.Indexed
open Anchor

/-- The primes in an inclusive interval, in increasing order. -/
def slicePrimes (a b : ℕ) : List ℕ :=
  let low := nibPi (a-1)
  (List.range' low (nibPi b-low)).map point

theorem slicePrimes_eq {a b : ℕ} (ha : 0<a) (hab : a≤b) (hb : b≤212991) :
    slicePrimes a b = all.filter (fun p => decide (a≤p ∧ p≤b)) := by
  have lev : (a-1).primeCounting ≤ b.primeCounting := Nat.monotone_primeCounting (by omega)
  have top : b.primeCounting ≤ 19045 := (Nat.monotone_primeCounting hb).trans_eq last_count
  unfold slicePrimes all
  rw [nib_eq, compact_correct (by omega), nib_eq, compact_correct (by omega), List.filter_map]
  apply congrArg (List.map point)
  refine (List.pairwise_lt_range' 1 (by decide)).eq_of_mem_iff (List.pairwise_lt_range.filter _) ?_
  intro i
  simp only [List.mem_range'_1,List.mem_filter,List.mem_range,Function.comp_apply,decide_eq_true_eq]
  by_cases hi : i < 19045
  · have low := point_le_iff hi (a-1)
    have high := point_le_iff hi b
    omega
  · omega
end OMA.SemiprimeSeven.Indexed

namespace OMA.SemiprimeSeven.Band
open Medium Anchor Indexed A357741Sieve
private def cutAtWord (k : ℕ) : ℕ := (if k < 12 then (if k < 6 then (if k < 3 then (if k < 1 then 0x3772b10d961163536d68d02c7e32d579cc6572c304b334bbe35e2d9d9c4b0dc0b2ac55f0a522bd27bfed098ac22248bef48b83a8212712c7d86fe1d8eff46eb10019baff45ee84715a84fc4e16831151ccc3c356a0cb73ac293a9f07d6bdc1533b202b0770000000 else (if k < 2 then 0x4df18d5360dcf4d12d9d327f434c28ded2eb8164b2fe292ab89c4a2808126770b490e44921e9ca47e34fd1d22b446aa42918172d455c6f112b8cc43f8b2d0cf89c427e31506e2cf40ec2bd0067043f4091cf97f613d78a58f2276a3b9492cea61cd3993a8ce21c7e else 0x5691c91599f55563cfe158425155e25e556cc095582e795544bf551d6e953a25554b1e5551e7725440e79501a3653ca0714e2f33534b7414c25a552c44cd49f61c523436547a00c51989794519c750f2a494270895042fe53f9af14f87e313c9ec44ec3c8d39725b)) else (if k < 4 then 0x59f9a2567a46b59d793d67174559b322966805c598c0dd65de0559626e16533ab5936905647faa5908b1d63c3c258d905563002458a609d622cdb586fadd614c645835bb1605fc957f97c55f697957ba32d5e63855776bdd5d4f52572f5a95c265e56e297d5aeab6 else (if k < 5 then 0x5b4b9516d11eb5b3d1396cd6c65b2e0b56c98a65b1df916c56575b0cfa96c11a75afbb0d6bca655ae8db96b7c4d5ad56556b2ef95ac1ed56ae06a5aae0fd6a8e855a98cd56a37215a825dd69da4c5a6aa5569788b5a514716910955a3652d68a0b15a19551682726 else 0x5bca9f16f213e5bc5dd16f0d4f5bc0b216ef8175bbb3bd6ee21b5bb584d6eca125baf6bd6eb0885ba8b1d6e94a45ba187d6e76e45b99c596e57955b921bd6e39e35b8ad256e1ba55b82d656dfa2d5b7a1656dd4e15b700d56daa8d5b64fc16d7c9d5b58e996d49cf))) else (if k < 9 then (if k < 7 then 0x5bf3cd16fcc7f5bf254d6fc5be5bf07fd6fbdd75bee7b96fb6365bec9896fae5d5beab056fa74f5be8e796f9fed5be70116f97b95be4e996f8f775be2ccd6f86b05be079d6f7cca5bddb196f70755bda6ed6f62ad5bd6d9d6f53f75bd31596f44065bceebd6f3351 else (if k < 8 then 0x5c03e81700e035c0325d700b715c028bd7008c35c01cb57005a55c0107570024f5c002c96fff075bff5e16ffbe25bfe86d6ff87e5bfdb316ff4f75bfca756ff0515bfb8316febd55bfa5b56fe7135bf92916fe1ef5bf7d056fdc775bf66996fd6dc5bf50f16fd1a3 else 0x5c111d17042835c10211703e855c0f315703b135c0e5d970380a5c0da257035475c0cfa570328b5c0c40d702f665c0b6d1702c105c0a9417028895c09a7d7024bc5c08bf17021205c07db9701db55c07029701a6d5c0637970176b5c057a97014855c04bf5701175)) else (if k < 10 then 0x5c192017064485c190257063bc5c18d857062e35c1895d7061e75c185357060c85c180b9705f945c17c05705e525c176e1705cdf5c170a5705b7a5c16abd7059825c161017056cd5c1554d7054265c14b9170514e5c13ea9704e0d5c131dd704a945c1221d704696 else (if k < 11 then 0x5c194b970652d5c194a970651b5c194697065145c194417065065c194157065035c194097064ff5c193f97064fd5c193f17064f85c193dd7064f25c193c57064f05c193bd7064ee5c193b17064e45c193597064ca5c193117064ba5c192c97064b15c192a9706495 else 0x5c19ad97066b05c19a997066a05c19a6170668c5c199f17066655c199597066505c1993170663c5c198b97066225c198457066025c197997065d45c197017065b45c1968570657e5c195697065455c1951170653f5c194f970653d5c194f17065385c194c170652f)))) else (if k < 18 then (if k < 15 then (if k < 13 then 0x5c19c2d7067095c19c217067065c19bf97066fd5c19bed7066fa5c19bdd7066f65c19bd57066f25c19ba57066e85c19b9d7066e65c19b897066e15c19b797066dd5c19b6d7066da5c19b657066d45c19b357066cc5c19b2d7066ca5c19b217066bf5c19af97066ba else (if k < 14 then 0x5c1a03d70680e5c1a0317068025c19fe97067f95c19fad7067e45c19f757067cf5c19f297067c95c19f217067c55c19f117067c25c19f057067c05c19ef97067ba5c19ec97067a85c19e717067925c19e0970676e5c19d6970673c5c19cb570671a5c19c65706712 else 0x5c1a8a1706a165c1a8017069f25c1a7997069d65c1a7297069b55c1a6157069525c1a4597068e15c1a2d170688e5c1a1597068475c1a1197068455c1a1117068405c1a0fd70683e5c1a0e57068385c1a0dd7068365c1a0d570682c5c1a0597068155c1a04d706812)) else (if k < 16 then 0x5c1c7797071325c1c2717070125c1bde9706ee65c1b951706dc25c1b519706cee5c1b2f9706c9a5c1b1e9706c4e5c1b0d1706c0a5c1af81706bb65c1ae41706b725c1ad31706b2c5c1ac11706ad95c1ab19706a9d5c1a9c9706a525c1a901706a315c1a8c1706a2e else (if k < 17 then 0x5c239b1708cb15c22b997089065c21d717085a25c20f817082255c201f5707f0a5c1f821707d445c1f251707bf45c1ed51707aa45c1e7f57079525c1e2a570781c5c1de017077005c1d9e17075f25c1d5497074d85c1d1957074055c1ceb970736c5c1cbf9707270 else 0x5c3883570de2c5c368c970d6425c34b0570cf915c3334970c9f85c31d5170c4c45c308e570bf985c2f49970ba7e5c2dfa570b5765c2cbb970b08c5c2b99970ac685c2a87170a8025c2974170a3905c28469709ea85c271617099b25c25c717094645c2488170904d))) else (if k < 21 then (if k < 19 then 0x5c6d78171ac665c68d29719a685c645f57188865c5fe2971767a5c5b6a17165025c573a57154bd5c533017144da5c4f6317136da5c4bf697128ea5c48929711bf15c459097110b95c42d957106b45c408b170fdf85c3e70170f57c5c3c4c170ed1a5c3a4e170e590 else (if k < 20 then 0x5cfc5d573d4f05cee4c9739e3e5ce11a9736a5a5cd42617338185cc8471730b1e5cbd79172e11a5cb357972ba425caa2017297265ca19317276295c99ce97258085c922e1723a745c8b0d1721e485c841b57202b85c7d93971ea7e5c77cb171d4145c725c171bf64 else 0x5e8017979b9365e5cf01792f8d5e3aa7178a6915e18ff978225c5df877177a3605dd9a05772af65dbc81576bcc05da28717659425d8acd975fe3c5d7498975a83c5d5fcf975575a5d4c699750dfe5d3ab4174c94e5d2a1417488d55d1a6a5744ac25d0b279740eec)) else (if k < 23 then (if k < 22 then 0x620f0c987938661bbcb1864fd8616c9618518cc612135983f44560da80982e2f060984d981e22e6059c6980f0b0601f1d1800bd45fe6b557f2d925fb0e557e5c005f7dec17d93bd5f4c8217cd2fe5f1dae97c1dd45ef24817b76a05eca3117add0a5ea48e97a48c6 else 0x6b03711aa4d1a6a262e9a6f18d6955e89a3ce966894af9a0e31167df1619e1d946731ab99b7978668e24199079e65f8b8996c524656cb7994a8d464ea3c192ad38646e15190cbf963fa1718f0bc4638d8998d66ad63269a18bd30462c40a98a52e26266de988e8fc) else (if k < 24 then 0x828ae5a05b8a68058e45fd286a7e42aa9f50f187c4da79ed7c197a76c61e6530078ba169df965e7717041d939a6758b781d331697414295cd87cd72b5901c83aad716c191c3381870329d1be6c896f073c1b9e2056dedc61b5a21a6ce8049b1a7de6bee881addb12 else 0xb78a03adb3236b4276e2c662caaf1c922b2c4a8aa58bcaa04a28a5dcf768ed9daa19e7a27e58289d9cd5a6ecb5899d97aa60342c964da3252648c92f08ba45526a8fc6352390cb88ccbdd62d82d089ff0fa229d72875a17a185baa84dd6d20ebdcc)))))
def cutAt (i : ℕ) := 44666835096 + ((cutAtWord (i/32) >>> (26*(i%32))) % 2^26)
private def deltaWord (k : ℕ) : ℕ := (if k < 12 then (if k < 6 then (if k < 3 then (if k < 1 then 0x3d879c789760ec23b1cdf1238679c6e0b74d66181a0f47329bdc621e0cbdd4c96e7602c1bae54b5a0a23051358d724c9a845a164832a70f5a971c8d7834aa5c602be8ad6c5133cc22170c43884105bab908b4ca0bc5340befd000000 else (if k < 2 then 0x567b92ac027d560daaa815d547f42a7eea54dabb296d62524680a35a71443cca8359a4fc2449e2b153993426d7e24cf3ce9864812dac8254dd949c68091d63d2025aa38fd5462f308a6df510d89a196f6421d04820964ff9239f5d41 else 0x600bacbfb9e17eb3fafbe045f4946be28ed7b795af53ae5e6e8abc66c977dbfaedc3f5d7874ba6eb973d2b2e57c05c6862b83db16f4d7adc2315b3380b5bf6d6a2282d16ee59cffab2e06964355ac53bb583e06afa3415d8ec2b78c1)) else (if k < 4 then 0x63d3ccc782ad8eb9cb1cd3563861ec6e1898d6c031a20d632c9ec629118befcb1713362c884c55bf58a4b5313bbf625af0c47a75887a4b0ff8d61de70c379c1866b5b0bc03615476c25f6584267b0714d60bab4c1220981977301ca5 else (if k < 5 then 0x654b6aca872194edcb2997e652a8cca439d946333287b86505dac9f80993c8eb2742164dddec9a579931e3b25e3f64b176c94c7d926c13247c564839ec8ee7d91aa9b22ecd645020c884fd90d0cb212c064167ec80d658fda1b1f2c8 else 0x65d746cba9819748732e7a865cc6acb92d197196b2e19565c012cb794596e4d32dad565b1e8cb5bf596a7c32d2e565a170cb39d99661fb2ca15659002cb17ad961d7b2c15b657dcecaf16d95cc9b2b69f65670ecac1319567bb2a966))) else (if k < 9 then (if k < 7 then 0x660482cc07a1980c2b3011166011ccc001597fb6b2fede65fcaccbf72997e9bb2fcb365f86acbeeb997d93b2fa9865f3f6cbe59997c66b2f83165ef18cbdb7597b1132f54665e8becbcda597933b2f15d65e09acbbcd99770332ecd5 else (if k < 8 then 0x6616becc2c7198570b30aad661506cc295598510b309e766135ecc25dd9849ab308fa66117acc221198425330809660f9ccc1e41983a6b306f7660d46cc1941982ffb305a7660aa2cc13e19824ab3043366079acc0d99981803302a0 else 0x6625eccc4aa198930b3121866239ecc463d988a8b311166621c4cc42ad9883eb3104b662032cc3f85987d3330f68661e58cc3bb198755b30e65661c40cc3781986ce330d5e661a3ecc338998653b30c6e661872cc3009985e7b30b97)) else (if k < 10 then 0x662e7ecc5cf198b9a33172b662e40cc5c4d98b80b316ed662dbacc5b1d98b5a33169e662d10cc59cd98b2d331644662c4acc582d98af93315d5662b54cc55f198aa3b315116629cccc52e198a3f33144266280ecc4f35989c433133d else (if k < 11 then 0x662eaacc5d5198ba9331752662ea2cc5d4198ba7b3174f662e9ecc5d3d98ba733174e662e9ccc5d3998ba6b3174d662e9acc5d3598ba633174c662e98cc5d2d98ba5331748662e8ccc5d1598ba2331743662e86cc5d0d98ba1b31742 else 0x662f16cc5e2998bc4b31788662f0ccc5e1198bc0b3177f662efccc5df598bbdb31779662eeecc5dd598bb9b3176f662ed8cc5da598bb3b31765662ec0cc5d6d98bac331758662eb0cc5d6198babb31757662eaccc5d5598baab31755)))) else (if k < 18 then (if k < 15 then (if k < 13 then 0x662f34cc5e6598bcc331797662f2ecc5e5d98bcbb31796662f2ccc5e5998bcab31794662f28cc5e5198bca331793662f26cc5e4d98bc9b31792662f24cc5e4998bc8b31790662f20cc5e4198bc833178f662f1ccc5e3998bc6b3178c else (if k < 14 then 0x662f7ccc5ef598bde3317bb662f76cc5eed98bddb317b9662f70cc5edd98bdab317b4662f68cc5ed198bd9b317b3662f66cc5ec998bd8b317b0662f5ecc5eb598bd63317a9662f4ecc5e9198bcfb3179d662f36cc5e6d98bcdb3179b else 0x663010cc601598c01b31801662ffecc5ff598bfd3317f3662fd8cc5f8d98bee3317d5662fa0cc5f2198be33317c6662f8ccc5f1998be2b317c5662f8acc5f1198be23317c4662f88cc5f0d98be13317bf662f7ecc5efd98bdfb317be)) else (if k < 16 then 0x663218cc63d998c71b318cd663170cc628d98c4733187c6630e0cc61a598c3233185f6630b2cc615598c27b31849663086cc60f998c1cb3183466305ecc60a998c12331821663036cc605598c0833180e663018cc603198c05b3180a else (if k < 17 then 0x6639f2cc72e198e39b31c366637eecc6edd98dbc331b3b66360ccc6b8598d62b31aac66352acc69f998d32b31a4d66346acc687598d04b319f26633c0cc673598cdcb319a3663322cc660598cb9b319676632bacc653598c9cb31924 else 0x66513acca031993be3326fc664d0ecc988d992dd33255a6649f8cc927d9921fb323e5664708cc8c9999166332270664432cc8729990c0b3212d6641c0cc82419901f331fe4663f14cc7cd998f6ab31e76663c26cc770198ebeb31d39))) else (if k < 21 then (if k < 19 then 0x668c26cd13199a1c0b3423b6681e6ccfead99f2fb33d1d6677c0cceae199cc6b33869666e90ccd8f599aa4333448666696ccc961998b83330a0665facccbc4d99733b32dc2665a50ccb239995f9332b5566557ecca8c5994d5b3292b else (if k < 20 then 0x672a04ce44319c699338981670b90ce08699bf4d337b5266f05acdd4959b916b36f5b66d940cda85d9b3ce33653466c5cccd83119af4c335c6866b4bccd61559ab2c33545d66a4d0cd42899a779334d5466977ccd28e59a46533476e else 0x68d8f4d18a39a2c68344ef6688a7cd0eeeda192db4292468406ed05e15a0781b406e167fe8acfe0259f88733ea7a67c81acf77259ebe233d1e967986ccf1b4d9e0ddb3bcb5676fd6ceccd59d75ab3aa41674baece86259cea5b39915)) else (if k < 23 then (if k < 22 then 0x6cce30d93e75b1c6d36225a6c18d6d7dd21af150b5cee06b772ad6a431acb73b585516ae8ced58f31aa9dab543916a67ead49345a8b02b507b069f2d2d3adcda6ef034d0b16987fcd2df95a560db4a0fc692c56d22deda407e3476a4 else 0x76ba10ec7ac5d711ebaa7ae74df10e8e511d025f39d17f733ec6e5b99dc9f66b910f571cac8e2ee4dc4960b86b92708b22e08409bfe86b7da116f709ade5f25bbc22b759c16e783adc7bbdb8139b6e69d6d9726dac57db4befb67f30) else (if k < 24 then 0x90d8cb1f37d63999c469caf8c161115f99227b0444715187e0530dccda17ce4c283be8422390686de09a40c0cb4180cad7000ba5fd1c5bf46a57dd8a2fa4e0df1e7a3de8707b2dc2f51e69e7dbb3cb20778d400f08ddddef83bb9d21 else 0x32e8cc65688dc7e4d78a1bab0927c5fcddebd025f74f802e01b6dad126b34f83621c46bb788d66094aab2f351673e9b031526dc2a304bb427ad67e0c6ceeb159c37213545ee6468acbcea4962bf1298b564db23490f1a)))))
def delta (i : ℕ) := 0 + ((deltaWord (i/32) >>> (23*(i%32))) % 2^23)
private def sampleWord0 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0xc860ee355addeeb569c4e2f519dc35b7094574c8a10fc9351abd2aa0d1e1f3aa758ac9689748e1b0867b99a504703493c903c95c4c00419f510c1984b2bf249fe6337c2cf4deb1773b5d3000001779 else (if g < 2 then 0x9090a00111f22241c24282a29241f262f3c42443a2c2c373b3c4668707f7d7868716856576b5f75665d6d9e755a6b6e8485a9868faebbbf9ea68777684a1f264440a3b5d30268 else 0xbada698e595f65a4d049041350f3d134a1934d489e820a297944988eb96b89340b30b20118300634c0052157178a182e4597d4440a02e6)) else (if g < 4 then 0x422122221310353137aa8778a778468bcfcdbcedbea88ef98887979479b8896145c254597d0014 else (if g < 5 then 0x556546446788665565665546688967aa9aaccdddedfdbaa8769635775330225445d2445c250044 else 0xaaa6aa990555555aaa9555555555a95545d2b45d240012))) else (if g < 9 then (if g < 7 then 0xa9555aaaaa955000005555555555555545d3045d2b0012 else (if g < 8 then 0x3946a5001585556aa5a940055540000045d5245d300002 else 0x54222328786746545465654665525565655311032256567667778999aacddcb945eae45d520094)) else (if g < 11 then (if g < 10 then 0x8a285e51948e69255045659334d39249358d1c318300420a38624b1c30821ca2cc44b2cb30c39149659765a69a6575d74683345eae0176 else 0x46a4e2246bd5b560ad94776d501d2c0401626c55385d21d396e9111b4edd9a7428509f2e244051c305172e6ce183e7132f72cd8b84a68c134a71f468330137) else (if g < 12 then 0x9454204a25328d663a190687222000644c5f3d2050288512512ed96fbc61300713098eeb7e466553db0dd6f5559acd24d2da8596a751aad569b64a0d7a75257fbe6070b934da7f2663b6a4a71f1269 else 0x71725f597d8f77ab935e002e64774d59645e523352372c404a83985663718b0b163b6a0718))))
private def sampleWord1 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x4aa81228d3a23cfe9c45a510c99409c4d88544aad46b572b8594b644a7532e66a4365ce86db5140a6662a9aeba643558c7d27160782609800fa9a48a9522fa5c380c02f30ab916bd3b7ec000000bd9 else (if g < 2 then 0xa7a3a78d9b8b7777635261463f3e463c3749515f63473a474b2e4258648399a3937d8d7e8f8c7c868f6b7964483e382f0d001a0e473e46573b344b5350486c94445933b7ec0948 else 0x6974595db61644818524b38f30d2c225065f6de9eba27b70c6bba4761968bebba489b7628545d714040c14b2c934e25845b1c445930186)) else (if g < 4 then 0xac60d7c1ce6bdcf6b18b73dca425695212c6b9af5ad2a5423063def8b949184203996a842f3856b445dce45b1c0145 else (if g < 5 then 0x321013346544341211122478755457abdd975344457589aaaa9b97667756634245ed045dce0024 else 0x54005556aafbffeaaa5555500155555445ed645ed00002))) else (if g < 9 then (if g < 7 then 0x5554000001400555aaa955555555555045eda45ed60002 else (if g < 8 then 0x60006ebb99669aaaafa540055000000045ef445eda0002 else 0x549474351201131054145575255445766679a8658bcddbacdddedbbab99889974604645ef40074)) else (if g < 11 then (if g < 10 then 0x2420474d03913138e29299a9969a1f5da5575a05d445351038b28e4103d134d40e30d2440030ca20830e3cf38e34e48d469c34604600d6 else 0x446589b2c48e8d3a8d2a14ab521d3280ea1180092768fd2af6705a2122248904e8d19e4688988282489434a941e3e508952e6111d46ad2a24a941469c30227) else (if g < 12 then 0xbcb2aed0d0d1d3e19db7beaac7d5c5978ea5a260a47972838b808b9263636f61291b4100162e3a48546439586186809bb7b09eb8c8c0babdb89c8e86676c738163e054a9410818 else 0x574a9eb0b183af809a2831004e7ca6a251983a4334315861783c5d59a7578b31b63e050578))))
private def sampleWord2 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x8b9d6e3143214c34364c5a5d2c190f200a041b01165b1b1b1423495d54508871906835403bc9d4a4685a6f4332482c7f867700244e292b95bde9defaeaed9a6c3b8620000006c8 else (if g < 2 then 0x7a95a9a3a5b0b8a19b9ea87c7d746474746563646a6e4a2d3430242f3a4250526c584762555a4d443c333c202348412f252a4a4c3031351900204a7e62448282446363b8620828 else 0x1c40b10202c2072048897224cd1c2a3880504040892658a8f184d01c38813a66aa19416ce15ac64e57ac426c78d38442801a3830b1a3451545b94446360157)) else (if g < 4 then 0x6b1674a56e641f18ca31839ef5acc9321052a5ae94675cd692945aa73a118be2a63da8200640912b45e2a45b9400b5 else (if g < 5 then 0x87788999aaa9887766577889c9886a756356346668888564853000121434668745f2445e2a0074 else 0xaaa45556a9a6aa555555555556aaa55545f2a45f240012))) else (if g < 9 then (if g < 7 then 0xa555555555054015555555555555555545f2d45f2a0012 else (if g < 8 then 0xa85aefbfa9655aaa5555455aaaaaaaaa45f4745f2d0022 else 0x8296b5294b5ad06398a000062218e7498a5325ee7bdab5298b6ba106b5ab639cd6b5ce6be0f83ded460b545f4700d5)) else (if g < 11 then (if g < 10 then 0xb52b6829b5c6f7eeef199de7291ccc73cc208005434e85ad4b73d4912d2b7be4d6296953a34a52b646a26460b50165 else 0x72be53b68a10c965099b166ea12f9121f303868e911c443931a1068726609002880da95cedf4783262c8830dfbc89163c36ad1fbd8531f454a96b46a260457) else (if g < 12 then 0x7f715b4f094c4b2b3d3829484f36000d1062a4a75f39040804334d5f65737b9aa5865a5b4c50423b1a0719152b5a71656c766e799aa7b8b6a3acac8e879395be63fc84a96b0be8 else 0x676732a6b3bfc3a6608d5517385036330f42657e82262b2a0c20310009678b53563fc80678))))
private def sampleWord3 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x4fa8d72ce5f309406f5527568c356a758ab2642e982b23812932d16e244be6047ad580bea03f980eba15d2e355a4cda2ed36ca6cce653516028210015cca36158914f185d381088c3b9400000008c9 else (if g < 2 then 0x2420182f3b355b6469686659646060767474798378707e7074705f473c4a54404241425d6d5f594d6950482e15161408170005020b16444c6865685f68384e27446523b9400278 else 0x930b20b38f4d46df8a9cb0a6ca237dd4cd49d825923ba5926a5e69c4d05977e0ae045e48a4907547ec69d48b34d2c245b70446520026)) else (if g < 4 then 0x94e939465184a328be119c674ace707c165194a71808653dce6b1f09deb5935c8308c96250c5463045dea45b700105 else (if g < 5 then 0x22344333100222333456533123267798678888855543667789ab9a8888a7523145ed345dea0014 else 0xa556a554405aa55556aaa5555554555545edb45ed30012))) else (if g < 9 then (if g < 7 then 0x9555555556a95400555555555555555545edf45edb0012 else (if g < 8 then 0xbabe7a6465559abfaafaeffffffffeaa45f0145edf0022 else 0x23224688977861104431134445552544545acadcbcbcdcba97877655456886744606545f010044)) else (if g < 11 then (if g < 10 then 0xb2969f69c7a47d10c028d55581954f6556dd75d75a6d762361971f6dc79c8638219689639ea9a6924969babaebbedbed469c74606502d6 else 0x20989a01718f967765df25cb4ace7cf6b9afb6f7e3d6f99d6197134962484d130f71d6125115668238636d454c10a3124a962469c70126) else (if g < 12 then 0x270a0f0037554e7c6d5f695356712643766e4a22353740083d2e696f583d4563522b2f3f5d3c4a453f2f2b39403245546f878080886c5b4c5c5e49312728182d6406f4a96202d8 else 0x13caa94c49e12682a31229678344a4763243964a6833352474240b0007e409ed5c9e8b39e6406f09e9))))
private def sampleWord4 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x52a60a65b26938b8683622166b0512a8d2874f94cb4633f26552a9684464d1e92415c4f97e3ee093c9a59a3cfa5eb5a453bb15c22f118a40db8855b2894e60642794abc4f000e2a63b36c000000a69 else (if g < 2 then 0x2c25202331393e37313e3f495346312e1a28282e2c22230b140702061b191b0b0f001224301c161a2b1829333a3c6f765743717975677b888b613d2f3a461c2a441023b36c02a8 else 0x8a0925a238a38e09f0cada71ae875c79b7607a7b2bb67861b70d2e8e8caa9a3aeeba86565cb2450086e369549638d6a04564d441020206)) else (if g < 4 then 0x94e1084e518ca107b14a4ad6a4ae0e7418d7b16a736328c6508b56941484200ca4ba11846afb6671458ec4564d0115 else (if g < 5 then 0x666778a9abbcbdbbabbbab8868998ba775779ba8853443312432332024336676459f6458ec0064 else 0xf98f88001ffffe80459fe459f60001))) else (if g < 9 then (if g < 7 then 0x5555555556a95555aaaaaaa95555550045a02459fe0002 else (if g < 8 then 0x71a68004a4d24db924b247236da6d26e4976db6db6db5b6c45a2445a020043 else 0x45324865111443474566677aba9787888864551232000112323344434344423445b8445a240044)) else (if g < 11 then (if g < 10 then 0x5125e048a00d3c925042075b6d97e071c5597629689e68a07a271c8638278e79239239259e57d74d255655a6d75985d44654f45b840146 else 0x82758a2005ce2b5cb95286eba1b060b5325325d0a956a9dcc6ec15ad4c9569f4ab1baa4874e1c5ac1e4a9322cd5a56eeddaf56dddb50e3bd4a4c84654f03d7) else (if g < 12 then 0x2103304e4972528d83bdc1d2a9b56479706d8c9359351c3e2c34413117170023473e563e4162638e7b82a8a4c3abb5b68e8f786b70778e73727077826a8a776363b4c4a4c80638 else 0x2c963ae5ea9cd870afce088360f43432000b4520628188a2927120d8ee37544271648b03a63b4c1649))))
private def sampleWord5 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x354553433f583d2c3544492f45243a3e241c553f16487f83948d82757246538a8e75b4c855004b4450c5e0cfcfdfa682b888f7fef5c7bc85e2d7ddfbb9ca66253b556000000258 else (if g < 2 then 0xa946b68a736b55a2f285a8f252bb6ce1bbb68fa1c6c976cca7260da752b860c284502352b138414003004450d347f0564b9111bacacbda55443453b5560557 else 0x2d244c28b50d4d6615698925826c2685844b3e275a863821a2faaadbfd30a593978aaa9f79e6e58de7d118f58f2c024945874443450096)) else (if g < 4 then 0x420e7294c94906300463214c4318c74b5af8422949d2a520a3298e728c684144011065190654bce445b0c458740045 else (if g < 5 then 0x555555434121133311131532456657778677665644489997566665001222344445c0c45b0c0044 else 0xfffff8000000000045c0d45c0c0001))) else (if g < 9 then (if g < 7 then 0xaaaa9aaaa95056aaa9aaaaaaaaaaa95545c1245c0d0012 else (if g < 8 then 0x24040a72dbadb2d9246e491b6e369264820924924924800045c2c45c120003 else 0x629084b149639cd4ad493ad4739860108032a0e9520a33a4ea4ad8e8460f7b9ee7bdd08c210839ed45d8c45c2c00d5)) else (if g < 11 then (if g < 10 then 0x30c35440a40c20020c10c4935154d686ca245554955d55d145338a18a28d28710824c40f40f34b34d4124114133903d0466a445d8c0106 else 0x1d233c5d616182696b68656a5f71626260675b49555458635e716663586b5f5d4e56544c494033321f11191f1b14090c160b0c010d1f1f2c292c24161711044a653466a40048) else (if g < 12 then 0x5c362e4f4a13473d3e3a2f3a6b361d425269764f7d1a00044446546b6b4f2e1c0b292a3b4a433b536e68959ebfc39d90869895726d3a4e756d757f8e85727c7463b184a6530748 else 0x7e4f193b083b28233c23248cbb97b57937133829001f4e8c9a537db79c7e8aebd63b1807e8))))
private def sampleWord6 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x5b63624a474c435c6143538ca0c9c4d3d7a0aa86875594809ba57340002f5d632d2a182a26123128a7a99bd3dd9296d4c67346610982a8c7a4e1c2a75e6c55363b6fa000000368 else (if g < 2 then 0x6960625a4f52454c50463d434d5c463448351c211e3048271415262420171a0e000d1c394e4b4b7b7a7e8268757a778b7561615c52425b530c060a364c546361444233b6fa0618 else 0x50bd7b974e1bbc7d0a2c57909ebc80f9a3873061447efd9b570e1bba7afdab0548111f38508951c48990244050600082841638c1c3e90fa84599a444230287)) else (if g < 4 then 0x9c5cf7b9ac7358b739ee5b1ee6296b63e117c18b3a54c4a90c63944008ab63e1484adacea0e8ca7245c384599a0125 else (if g < 5 then 0x88888878989bbbc9ab9a987799b8978756657676873410243469cb988765586845d4445c380084 else 0x9556555a5515555aa55555555540555545d4b45d440012))) else (if g < 9 then (if g < 7 then 0xffffdf008000000045d4f45d4b0001 else (if g < 8 then 0x6dc4894db4da6924d349129244929100949b6db6db69249245d6c45d4f0023 else 0xcc939cc65b18d73df09422e73dee7354618cc751c840842319ce520c6220c8420821004221080045ebd45d6c0005)) else (if g < 11 then (if g < 10 then 0x5cd54f4134cc45330a3492ca1cd3104d33820000ca35351765c6d151859849348d34738f3ce41871c81b6595115124904688145ebd0106 else 0x404cc14204c9001a714ac74fd7b97d252ae72f61b63a915b077226d19b0d9a82c54b050c1489d38b5cc1669572b5ac9a2561020b880ee0ba4a8944688103a7) else (if g < 12 then 0x339a894003020524a14da4164b170345aec67a3bde3006bae96ea155a09148d41a6576cb58309388f5224d447341164963424124d0944b24d126f32160f8953e1d8e87d409d8ca6d63f294a89406d9 else 0xe0907618c0053513518a9a4f26da2e984c5e5ef05c41ed54fabda24f357d37986708b47e63f290709))))
private def sampleWord7 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x11818000e201509c69351d516903f1847e64512b59aac5219d129b44a812a97338543a654896c48635f2a9eadf74b795ca279ad58e7848b258b0677bded19d903397eeb3f16c32243b5a0000000249 else (if g < 2 then 0x72de1c09299b3772e59a650a531b5aa5bb2565cc093480faa752da3248500080c74aa35a3c485041461e5b1231636a243b73562d292fa8b9442ae3b5a00397 else 0x6976db75c7dc75c79b85c5945963d038d48c3c91d25156e39216dc8a15d96e17e4d6d9d13133cc61b3cf04700d3020d8457e4442ae0186)) else (if g < 4 then 0x20c40114e73214a41cc64256b731908c6528b9ad63988318a64a4a7398052a0a84a98e7ad4c0912545a8b457e40055 else (if g < 5 then 0x444565554322310221435576566686548877666664676765454544575567543345b8045a8b0034 else 0xaa5aaaa5450155555556aaaaaaaa6aaa45b8945b800022))) else (if g < 9 then (if g < 7 then 0x555515500005556a555555555554000045b8f45b890002 else (if g < 8 then 0xdbe92304a4db91a69b6e496db6ddb5d77dbfffffffffffff45bb145b8f0073 else 0x544586d9b778998bbdbbcb774114046667becb8643345555444443402234442345d0545bb10034)) else (if g < 11 then (if g < 10 then 0x4e48de7e796faafaae966a27a9f61251344d45134a1893450c01442862451852072cc41348f55245140e34e3d2493493466b145d050136 else 0xd369eb06ac9b3e8d665c29d5b365b5a39f2e355ba656bda3a8f01cc474ddf353c8499700241954cd96b05cce13f95428d3a33e64db36306a4a5c7466b106a7) else (if g < 12 then 0x364a645f864c4d4754697889b9b7d2bbe9bb9da1c2a7756d99788b9eae799d6d6a6d909ab8b19f9883484b5d6e453c605d4e4d3e494b657e7f5d4d4e45453063ca04a5c70308 else 0x138d379adddefb922c5f2d16bc6666e858288cc5f0012c728857a98ca6835215129c8b32163ca009c9))))
private def sampleWord8 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x53555364615c40273332211f26122220181e393a333333212a2f46574a4c4334170005051d2e350a082a3f53627264867a9aa3ac9366455b676d9a736c6a5e430d335000000438 else (if g < 2 then 0x8e2865b6ec70d36c79c6ec76a25b71b2eaac971cf2ba5aa26e1a614561cb0401533c200c2471c275f5a15cc35b4975a80f2c80d3350286 else 0x8b12a6b5ac6a56528820188464ad8c5ad8e6b9b19c5f58ba2d7c619a3ef292e0c6a46b930ed939500f7930f2c80105)) else (if g < 4 then 0xaabaa899aa9a99aa8989773334442022123332101110221110121244567aa8880f8220f7930084 else (if g < 5 then 0xb6dbb5db7f76fffffed626db45924904004a4e58db8dc9640f8550f8220043 else 0xffffffffffffff000f8560f8550001))) else (if g < 9 then (if g < 7 then 0xffffffffffc000000f8570f8560001 else (if g < 8 then 0xa5410005555555556aa95555555555550f85c0f8570012 else 0x11333355777666778abbb88abbcacceb9a887744554445455555434332232210f8b40f85c0014)) else (if g < 11 then (if g < 10 then 0x414c72110528c6520049531a951ce96b612aded48c6307396c6316c49d2628c420044318c42188220fad10f8b40025 else 0x8246143d64c90c041254f561ae495c61e8967e496aa2ba6ab688a479d7e058d34e2d65d63d25142cd40c5164dc696513108ad0fad10136) else (if g < 12 then 0x240029d70d19b45efd6348a9532880d0f316efa3c598f56a96480b1c4cdcd9834812931a288293ce6246770182342f60c18f0e1c378c5ab216248108ad0327 else 0x433a5558180b191b4130746171a59a64473c3a181300101a3a3636382d431ed53162480438))))
private def sampleWord9 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x322c262b1517150100092232302420251f224952345138415665727a825b6b76958f9797785c535b3849336b837684563f1d1c3e2b532a3743472b623e4635370d284000000378 else (if g < 2 then 0x4cf34a14004624d5564d155579b596925968b29aaebadb2aafbb37cefb6094f4d445a79b865ba779f59ddaa9aade05870f1f00d2840076 else 0x2cb2cc3cd30b2ca20920c2cf3cd30414a2c93d03503944d659359775e8a285a69c85a6976e061034e20600228a1cc18a0f6a20f1f000a6)) else (if g < 4 then 0x54445310111112321342344645455778799a886757445466689a897888878aa50f7480f6a20054 else (if g < 5 then 0xdb6bb6faedbeb2cb1204920a68a2094e4924b6b71a72ddb50f77c0f7480053 else 0xfffaa5515556aaaaaaaaaaaaaaaaaaaa0f77f0f77c0022))) else (if g < 9 then (if g < 7 then 0xf77f0f77f0000 else (if g < 8 then 0x456abffeabfffaaaaaafa955555555550f7850f77f0012 else 0x7788999bcedcbaa86664423554334410001334444543445555667778898899870f7db0f7850074)) else (if g < 11 then (if g < 10 then 0xb6294a5f3dbda0b498e4214010154c53e97c66d9a56f8b56949d2fbcf39ee6b59c6b18c62d7ad6d60fa030f7db0165 else 0x5b7307da76b52f33a62b2804e538a67a0ae842b463a7568c664316c3b5ad8a94d7ad11a42117c613108130fa030135) else (if g < 12 then 0xb33aefc4c28f55d81d7e8c2c829c6a60f49914d4564889219a38f7eb37604194922d52860053197ed9b1e29baca28b2a161f11081302a6 else 0x3a46645f718d8c7782784a332b432e1f101522261e151b001b342a19343a1ed29161f103a8))))
private def sampleWord10 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x652a65ba916b364a9151b2c78d2542658c73c7caa9121c01430a1bc470ff0d09b66b487cb89a330e0b8934b18cd6c6624ea0b4a5aa8da33a0d2c80000003a7 else (if g < 2 then 0x38793255a9d5306cd59b97f0e4408912344871a13566f57284aa4e97388c8893c44000143112d70c592d68c5a356ce1bc08af23487480f9e0f2540d2c801e7 else 0x9467295254a4eb89462d635f47462e7ceb37422f63ad482166200ea7b8e6421528ca73b5ed2a5ed40f7250f2540145)) else (if g < 4 then 0x65554356666766763443545555776422222412324443132222101442357665870f7be0f7250074 else (if g < 5 then 0x2492926d204a4800534db6ca69b936d24b65b65b6d6a12900f7f60f7be0003 else 0xfffff000000000000f7f70f7f60001))) else (if g < 9 then (if g < 7 then 0xffffff80000000000f7f80f7f70001 else (if g < 8 then 0x6a11155aa96a55556a955555555550000f8020f7f80002 else 0x98655534210232335563235522242443222232232344444555666665665666660f8450f8020064)) else (if g < 11 then (if g < 10 then 0x331f6abe2b2a1485a8e95250d410620802208cc74a4e62104229882110e841ce93a1295a9274a0e80fa670f8450085 else 0x9e67d45df6a16d830a1410113154873cd3cf54f49459c5d34db6d45d255c69c81d5dc61a86089f75f7da6dd8a376395f1083b0fa6701f6) else (if g < 12 then 0x425c9002ab23d0b3160c5ad3ebcd9b62f69e572abf70ea2384a8d4123e856a4406cf194b020b358811bf893a74dab6e444973623876e1e3d162561083b03d7 else 0x1e201e00316f755d5f424d6140475462746e66593c637c63846b5b51351e1ed851625601e8))))
private def sampleWord11 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x37372508130c2f3634222532293e283c2527221a2225403022343d43251e3b34363e300f08092a2c2f54634c6d918b6c5b41132a0d0d162e2b4711001f34533a0d2a90000003a8 else (if g < 2 then 0xc79766bddcf66bc76aad5993e9d19f432ebcf7eb58bb5af50913eeddb9773e6cd72a4b87157b77291222426cc82003caa15098c1e6b3acdd0f2060d2a905d7 else 0x3a12b429b184e1083d498cf37b6355b5adbaca31b5f339256c598e708801524a862ce251d49625670f6b90f2060075)) else (if g < 4 then 0x33343323344555445445665767766765678633424422013444465576432442130f74d0f6b90034 else (if g < 5 then 0x33322222333332211012234324333334566678778664564333424434111223320f78a0f74d0024 else 0xf80fffff9fffc0000f78e0f78a0001))) else (if g < 9 then (if g < 7 then 0xf78e0f78e0000 else (if g < 8 then 0x455aaa9055556aaa95556555555555550f7960f78e0012 else 0x6c296db648e49224d96da29149365b924b2596db6cb25b240f7d80f7960043)) else (if g < 11 then (if g < 10 then 0x960677778cb9872842555477acdb99aaa7222442453335874555456799b978980fa1e0f7d80084 else 0xbad9eed73dbaee7c6eb34be49a8874c32b2eb2172389f4936dc5070803493cc5da61a5de69961a5955d882491e81e79f107de0fa1e01f6) else (if g < 12 then 0xbd334488376e6ad7863c66c7d4bc64c91ad8b2e0274a88e9938a519706185802a6d8a54c899ad7519fc89d3dfb570f5fca912654285329d2161f7107de0527 else 0x3e62dd1e11d4ce943072e1ebf892ac5394a94294288800291387c1ecdb161f707c7))))
private def sampleWord12 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0xaaa2b7aecccfc5c6c7dbdcadb6aaa0a8abb3bfaf96a3a5a8a2a3afc1cececfecc797b2ac9f7b6e64555351544d41152a18002e0a10398aa7bbb09064597584a60d2c0000000a68 else (if g < 2 then 0x3a5478e224480f16147903870e275290a9b38913b14a88e0b324ca8c0044598348d3ad6d21b2b48c96aa6b06154a715d407ca932c4a5c9950f20b0d2c00157 else 0x39cc95b10a6350d84614b41b074a93635f16a94e7c29094a57ad651a46328256e6a041100634a9240f6d00f20b0045)) else (if g < 4 then 0x78876676762333433234334111011013344556533455557556778455364897760f7660f6d00064 else (if g < 5 then 0x92471b8d371c4dcb75b2cbad91268824a72db2c8dcbfecdb0f79d0f7660033 else 0xf0000000000000000f79e0f79d0001))) else (if g < 9 then (if g < 7 then 0xffe0003ffffffc000f7a00f79e0001 else (if g < 8 then 0x5454155555556aaa95555555555555550f7a40f7a00012 else 0x895976db6d6e924b620490926e496b72cb246c00000002490f7f10f7a40013)) else (if g < 11 then (if g < 10 then 0x628e4000c222125439ef9518c62dad8d6b2a5ad6c67369ca51a52127c2339d653ad6949c6506356a0fa090f7f100a5 else 0x75b61989c9256dd4953d744318004a58b3c94144db7175543893481872893d55d666381fa1f59b59a61b6d76dc69e7a3108040fa090236) else (if g < 12 then 0x9349a2f444cf001a5cf9432e66d68ade02b3a5c71462599c27ea18a162e51a758c963872e5bb56480e15400c5181e7172f86ee045891a2cd161ba1080404d7 else 0x2048c7a55255136340347e2ce6ebd2162c68b9c0010d987b3a8401ecd5161ba0407))))
private def sampleWord13 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x584748313848344745344054504c4c6e7658687c938f94a99f9d7e7b6b73684e4036061e11332d130c0a290500152456554b464532393d53484779422d4145540d1e2000000548 else (if g < 2 then 0x284898c2a58a9628889962e9562450acc9b3064b9536750204c8d3a45e94d1e2c7cd1f4cc562e5268895002d0ab4e863bb8f1a7c878b58120f1170d1e20127 else 0x7c256b56b4ada12abe0f81c02194e961d4841c61294c942948498853b52d830eb4a90f510883156d0f5ee0f11700d5)) else (if g < 4 then 0x67877887777899999775766555556666677779632021121212111134566566870f67f0f5ee0074 else (if g < 5 then 0x6db71b92db65baedb6dffff6adc20124a49c4e349396c6920f6b80f67f0023 else 0xfe000000000000000f6ba0f6b80001))) else (if g < 9 then (if g < 7 then 0xffc0003fffffe0000f6bc0f6ba0001 else (if g < 8 then 0x401555aaaaae955555559555555555550f6c30f6bc0012 else 0xb1b7102546dc49b4ecb5d92345109169b4924526934db91b0f71c0f6c30033)) else (if g < 11 then (if g < 10 then 0x8ca2d5a94941948420601a0a6418a93910c73a33adab194e2e74613b51ee539cd7b54b6290852dad0f9290f71c00d5 else 0xaec8594d445875c5d72c72cf2072c00c018810a3440c61c82d465961b89b81c7de68d4174d565a7619a792492276289f107550f92901f6) else (if g < 12 then 0x7474655176708b6874665c6d5d7168595f62503f4d524f43443c1f1a17121600181c363b48454345443e434753484f5b6b7071646a6e736b665c584c5860626816118107550688 else 0x1ab44724b292af215ca70d2b0521c00044a0f033ea8a862c496351ebc9161180357))))
private def sampleWord14 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x1d1b0f0c191a0e131303091d1a2b252e3d3b5160666c6b5c6c677783768163483e44473545301d101d091b04000d3536271a02203a282a1f241f51364b3b3f230d186000000238 else (if g < 2 then 0x44a9aad50c182e60ddf3f850604f8af1d40950dbbd6109cbb78d5c3d8d1e03060c59af467942146aca0e245058a1c58904103553b380021b0f0cf0d18601b7 else 0x739895b1ab51064318a2210c73992c51d0541dce5a140290c100129098a1119485ae92ac5899a60c0f5b40f0cf00c5)) else (if g < 4 then 0x633454533311000001121344555555553233679aa776678a888999bbaa5573440f64e0f5b40044 else (if g < 5 then 0x33332220111000012122345444654554556443554444556688787789755323320f68a0f64e0024 else 0xffffe000000000000f68b0f68a0001))) else (if g < 9 then (if g < 7 then 0xf68b0f68b0000 else (if g < 8 then 0x451555aaaa5aaaaaaaa9a555555555550f6920f68b0012 else 0x925da5d9a4a224a20a492240254b6cdaedf5bb6b6db6b8d20f6e30f6920023)) else (if g < 11 then (if g < 10 then 0x673237acd86aa7331276753212356344325676576785574220248aaa987430120f90f0f6e30024 else 0xc26c5c5d114710024f50b66265d7648a69288e0b31be88227a4a6dd28b71aefd6cc2acb3ba89a49abaa9a27925aadb6c1073e0f90f02c6) else (if g < 12 then 0xcb531dca3731e9a9df3d45cd51b884fd92d2a2420f0210c283a0089546cdfb78747066af221c3851a657993e6cc932a3bb6cd97b370f20c31612e1073e0437 else 0x4f44788fa27a5d5e5a3732213343460e1e00184c5978604c4d311b18504f1ebe51612e04f8))))
private def sampleWord15 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x5f56606069657464696665441b2835452a2e291a1d1b1300090313211a132b2f1f1f344f5a4a727c674c5b6d76718cb3af82363f5d5a33421e09173430434a4c0d2f50000004c8 else (if g < 2 then 0x70ddb346ac9a306addaaf62e592d4ea13a4488912d388ca1a54991a43260b9a44890163208700123071b2a60aa542b9ac15ad17c78d120410f2680d2f50417 else 0x6312c52528524e2208465294a6ca919424f829473210a2046842d499ca315a0c543dee63962000aa0f7240f26800a5)) else (if g < 4 then 0x3334556666678898768799999999977778789888666644467779ac98899985010f7be0f7240014 else (if g < 5 then 0x33333444445556677899999877676566577767666667666865343322311001220f7f90f7be0024 else 0xfffff800000000000f7fa0f7f90001))) else (if g < 9 then (if g < 7 then 0xfffffff0000000000f7fb0f7fa0001 else (if g < 8 then 0x5556a559555555556aaa5500000000000f8000f7fb0002 else 0x55578887755676756567754343002122222210122323332334344455565565550f8500f8000054)) else (if g < 11 then (if g < 10 then 0x746528a08021ce65bdae62dcd6b1cd6356d6bd8a429ad5216b4a98f739ae7c20f73e318c18f7c2540fa780f8500145 else 0x1ce1065188577689a7aa7a1869d79b5164d465145886585f8d95964d024f34e3cb2020c608300418a1021492430000c1108710fa780016) else (if g < 12 then 0x312b1c3134413f2f33332b2e2f36223b1a00153a454c435251677a82718e88848676776c72837f7972757a7b878d84836a5b655a5c5c5e68645d574b4d495450161dc108710508 else 0x1f3f62c4ec28f526b866bd39664ba6438f4273f3e200103cb9a3e1ecbf161dc03e7))))
private def sampleWord16 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x69676571716b6c728378706558615a5a536b615f78615f5c4c474956424a4c47404c46596d5d4530434a3e5f475b4a0f1609001222181b171825606a5b42466a08f7b0000006a8 else (if g < 2 then 0x4965d66de7659a38a48209e39de69c6d759b51148f34f3d030d44f4072914061562c33db49c32261938e3e299e34700b0a46d08f7b00b6 else 0x31ce5208c3210a839c83314e849ca5090e4290c2298e75ad8d8398e7be0949c8a295261a94c380e50a7a20a46d0055)) else (if g < 4 then 0x49325248a45349b92ddf7ffed76adb4082494d39136ecd520a7fd0a7a20023 else (if g < 5 then 0x2400012012524db72471372ddbfdf5b6d96eb236dcb1c6080a8220a7fd0003 else 0xa8220a8220000))) else (if g < 9 then (if g < 7 then 0xa8220a8220000 else (if g < 8 then 0x15555556aa555555540000000000000a8250a8220002 else 0x965bad6514a56e48e5b65cc905369b92ddad92492c92db240a85d0a8250043)) else (if g < 11 then (if g < 10 then 0x2952a398e84a98c83d6d5210a6b5484a54b49442088000044118ca5210a521863314e6318a4210a50a9c30a85d0055 else 0x9e713e473bb62b17b9ca6254d519083a58d2008b5adcb518e954e738ebfcbe314ad2ad6354b8520f0b36c0a9c300f5) else (if g < 12 then 0x66e20446ac982a7d42dbd8ee1fc650c1e371e509124c4111e327162d6cd97285a816aa306cf16344080e124441c46843802434d9f4274d120f0700b36c0127 else 0x1119bb1f4f2c9e204f8156b61c8d8480365cb155290d061478f2214f8d0f0700227))))
private def sampleWord17 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x4a3f3c44444f4c313e4947495450313e47443f3e403232301b27392a395e60595e697f7a807b7fa2796f736f72a18e93b0bccfbebdc1bca2876e390e0b00314508e82000000458 else (if g < 2 then 0xf75df3cafe33c33c2fb2d7a279b79a9679b1c79dafd72b66a23a214933d85da9e58952422401440492c935734969cafa0a3d708e8203a6 else 0x52d8e520a53a125100a3210a830c6320c863152d641e929d086bdcc6a92a742ba9318e5a58d529270a7090a3d70075)) else (if g < 4 then 0x32222334455455545454333443321102234555676676778788764455675435320a7720a7090024 else (if g < 5 then 0x66666677778667778877766678977676555643332122011121234566676656760a79a0a7720064 else 0xfffffffffffffc000a79b0a79a0001))) else (if g < 9 then (if g < 7 then 0xffffffffc00000000a79c0a79b0001 else (if g < 8 then 0xebfba945555555556aaaaaaaaaaaaaaa0a7a10a79c0022 else 0x2402490137244c02532934db8db6e392db76dfedf5b76b6d0a7d20a7a10053)) else (if g < 11 then (if g < 10 then 0x338213548a78bbebacbaab99986a779a778a8aab7754322300234331102344330a9490a7d20034 else 0x2ca1800430091c720f34f31465344e48c31d8279a291e69f89c7e69627dd89e75a71755679e81b7975114513cf4125130b2ef0a9490136) else (if g < 12 then 0x8515b47671ab60cd3dd44a70e1388b15fb766a58b042a521d506071f1668d97163808c0a380031c38812245469b40a16ad5aa56336cc162f0efdc0b2ef02f7 else 0x101f3ec69598d6adc9a7327d774fd72600498b658a5bc27511fa014ea90efdc0207))))
private def sampleWord18 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x9b7eb54b7a6ad1953254a72e1b3b6ef5dc89cf172000047a350a58b3ab26b58b39b24c8729bcb86d98a472a10a95c9d2b98f62dae5d098ca08dd50000004a7 else (if g < 2 then 0xaefd7bdeebe8a23b29b2cc36e74d32df292781e71551151334b6cc2820c021138b6533cf5153c6415661823d31a22f730a30a08dd50336 else 0x65c71a71d81e75c6de6da5d75d66195134d65543ca2081c528624718a10424500224b18210528818524b34a30f4577590a6160a30a0196)) else (if g < 4 then 0x44444554443332234344443232323221234689545523311001000025757685540a67e0a6160044 else (if g < 5 then 0x49125249a4db6e4b2496d92c6e4b6dd75d248dc2490514910a6a80a67e0013 else 0xa6a80a6a80000))) else (if g < 9 then (if g < 7 then 0xffffffbffffffffe0a6aa0a6a80001 else (if g < 8 then 0xaaf915555500155555555555555555550a6ae0a6aa0012 else 0x24a0424539226dcb2448a44804a48a69b8db49b6e36e491b0a6e50a6ae0033)) else (if g < 11 then (if g < 10 then 0x320c54254e84a51831d084a0f72d6b41dac6398c62d6b5a58e5b1473a506288201088321065318e50a87b0a6e50055 else 0x3cf69c56286b6df4cb2481000001c628f28730535640c3cd34d10714524d3d028830a2c841359869e7a37db6145513080b1e70a87b0086) else (if g < 12 then 0x48851ab5488e071a1c008183c3112c791a64ab642f58a923774811b689362408cd942b68c0eaa40811a552c139940890a42058b102c815250ee590b1e70257 else 0x163458cdec69cd10307b11a271660480392a7c5ab006931a4d0ac14c590ee5902c7))))
private def sampleWord19 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x6ccdcb15ea96427919e3144207114ca9ac78f3e0bf60e634ca371b3377024c1895a1d3db7ec538912047529d8c47ed158058dea4eaeedfb208e51000000327 else (if g < 2 then 0x39034e1c93577e48608e09a1a33ae7be98eb9e99218e186281d6a371004015024110c81981655152065519879940f60d0a3ab08e5100d6 else 0x18c4120863395095216d494873a96b631ee8c9d0731ce9ce527ceb7bd6f2b56f4c739cacead8c1000a6e00a3ab0005)) else (if g < 4 then 0x4d22994dcae572592d4924d229c8d948b49c71c8db69b04a0a73a0a6e00023 else (if g < 5 then 0x44924900929269b911252725bb5d2329271b68a4936924910a7650a73a0013 else 0xfffe0000000000000a7660a7650001))) else (if g < 9 then (if g < 7 then 0xffc00000000000000a7670a7660001 else (if g < 8 then 0x50556aaaaaaaaaaaaaaa5555555555550a76b0a7670012 else 0x6d14512012e4b1c9247224dcbaddb6bb7fbfd6c92db6db640a79e0a76b0043)) else (if g < 11 then (if g < 10 then 0x7ba4e5be0c5ad6b294a2010e6418c529d2a5a9908c696ac2529ce7293dee741f083a308c6508ce720a9060a79e0125 else 0x7a79f3ab1bf2db2bafbf1c27a698e26933030c510008c20c39039048f25265451a762867aa6925927ae48a39217e289e0b27a0a90601e6) else (if g < 12 then 0x60b55a342d4f124894c0418003b164e1ccf88fe4c7a3223bb72d95ae5870f2446816ab5c9963c952dfb858a54a658cd92c4aa13ac44d19380eee00b27a0387 else 0x16c0bce11002c9c4830e0893d7a8521c182d63e40609904250c2d14cd00eee002d7))))
private def sampleWord20 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x917aa6deb9b8e7b3326ae54e51a558e2660b962052990e9c28b162b75200423a2be5bb76cd62972fe244abefbf2c17e7bfaeee841770af4708eda000000477 else (if g < 2 then 0x6cbd62b54a57ad588501f283048d1c20681000c60b1030402000849120710a550895a452c97c066f23b88b21fb970d9eab6ed1e3d76b9eb60a41008eda0367 else 0xad2f6aded5ad66f93d8b5a4c00006430caa6ca7083951a3e507412b7caae73a2f5a4e94b291a5f530a7480a4100135)) else (if g < 4 then 0xb6d96ddfe96496d9622416e4ae5fe4bbff226ed9636a392c0a7b00a7480043 else (if g < 5 then 0x9236e36e36e46db4d828944a4924512938d392db6d8e48db0a7d70a7b00033 else 0xa7d70a7d70000))) else (if g < 9 then (if g < 7 then 0xa7d70a7d70000 else (if g < 8 then 0x54556aaaaaa5555555555540000000000a7db0a7d70002 else 0x68a49b93245392391a2416db72c4938d94936936db69b6db0a8130a7db0033)) else (if g < 11 then (if g < 10 then 0x20d05188844190b4b16a749ec39cc43214741c6408c44218811002218441090c64254a498c73a1490a9880a8130095 else 0xbc92b6c5f6b52aeaada039ca75158d6d2fec6ff97b96342192c5afac56f6ace114ad50bdafbd6b5a0b3280a98801a5) else (if g < 12 then 0x7d7a5a6362616f78504b4b48291e130908000b0d111a1b262e26324f4f475454636c726f6767797978657976797b8d8e8b968e7e84908b838673747a81787e810f0470b3280818 else 0x12233c999a54b15bbb86cd2374e2cd00326d2c66684ead5c84e2414f630f0470247))))
private def sampleWord21 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0xd132a57c55694f8f116c3c36ef69c3b7ef3db1714ba36283263060c5728ceb23e7c81d1a48f34628c20024554b79d1f455443009f420cf5b08df20000005b7 else (if g < 2 then 0x927ba9b27aa28e296bc2bc2986989e71b51d75c8a2a255974d118a41320e30a59981908b2001ca10b0801cb2dcaedb270a33a08df20276 else 0x2144119883004443988319483298e739c86398c54297074a4d6d2508b60e731ac62947534c1324440a6890a33a0045)) else (if g < 4 then 0x9a999aaa987555433434455334443543332122324355721301222221344556880a6fb0a6890084 else (if g < 5 then 0xb6db6db6edbdb6dbb59246da6e344824929c6db95c8d392c0a7200a6fb0043 else 0xfffffffffc0000000a7210a7200001))) else (if g < 9 then (if g < 7 then 0xa7210a7210000 else (if g < 8 then 0x15654001555555555aa540000000000a7270a7210002 else 0x525b2d977f6172c6da28809a6c949b6e34db6d36e46e34920a7600a7270023)) else (if g < 11 then (if g < 10 then 0x5b54a48c20110ab4b1ca6b5cc5a9d083dac5a16c62dad83ded4a4c749ce83a10952527314e5310a60a8c80a7600065 else 0x40c41059ca2582279e65418018130c0914d149775a6576954d028224b2c925244f3135143d03cd30b4125935956166960b23f0a8c80166) else (if g < 12 then 0x634c4c4d5d535b4e3e4927271600182a2814191b21102430301a1110040711181c242a21222b3b444f51484f5c595652535d6269606a69667b78807f84786a6a0ef810b23f06a8 else 0xd9000209267f816b8a2e60cd6f1acd188995c464ff34d7688d9b14e260ef8101b7))))
private def sampleWord22 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0xaba7a697898e938c8686878d89787e917a7b7a6963564f706e79524d55485a342c290c1a24353f380e00183140557e8ca5a0b5c3c3a8aedaf2e2e3e4ecc5d5b708ec3000000b78 else (if g < 2 then 0x3cc40c24a04124910c2544d469775c7944917597185de61764c5a058a3040081c92033d12493904e07a4ba994e31b20b0a40008ec300b6 else 0xb52d493e3294677be2d2a5ad7c779bb52d9ce6d5aeaf8bdf1584a91934e8200a76c237bff1ac63b60a7230a4000165)) else (if g < 4 then 0x89a889889887899897789aabbcbaaabb989a88787675545433021035576566980a78a0a7230084 else (if g < 5 then 0x49249245229248a4926e44938c944a69229b92dd6d8930490a7b20a78a0013 else 0xfff80000000000000a7b30a7b20001))) else (if g < 9 then (if g < 7 then 0xfffffe30000000000a7b50a7b30001 else (if g < 8 then 0x55556aaa9555555555555540000000000a7b70a7b50002 else 0x33466778767545433444311023445334454544545454455555555555544444430a7f20a7b70034)) else (if g < 11 then (if g < 10 then 0x28d083040421d463a525429483a56e631aa429ad739ad52928529695358d6a94d7c1f18bdab6316a0a95c0a7f200a5 else 0xa6e9a48174ce40d4904d14111cb0401400ca35234f2872d55dc6da6163cd20844e4125134d76597dc81f7a28637e275e0b2ae0a95c01e6) else (if g < 12 then 0x6d7a6b5a666d7e817f75817d76667050616b5952534f40323b372c322a2826180000132f32382f252731394236403e3c46444e5c575e5d697b7a6f696961605c0ef6b0b2ae05c8 else 0x1b2c6eed5a814483ab6f4d4b058f57c387058c68701613003d33614de40ef6b0367))))
private def sampleWord23 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0xa005081028b314e450a25ea939f4a7521d46b95a4a34ebd9b9057a634a131162a8c103481dcd590f1beb336f64d1eaab34e80d8724b8a0308ea5000000037 else (if g < 2 then 0x56b1bb872ede3a70e5db464b93ac68d173150c19336afdb2f79022c27acda2958ad1183074d160050f993c8d5af72b5b315680d091854b250a3da08ea50257 else 0xbd2b2939ad7bd8e7398d5b986298c3100445310a6add384252b52bdd577ef7b79cd6d674a36a5f570a7110a3da0175)) else (if g < 4 then 0xb64bb4975976db6b1cb5c9634524d3482976bfeb1d89376d0a77f0a7110053 else (if g < 5 then 0x6db4920010012514492524d26e36936e39249514da71b8da0a7a30a77f0023 else 0xffe00000000000000a7a40a7a30001))) else (if g < 9 then (if g < 7 then 0xa7a40a7a40000 else (if g < 8 then 0xf87fe07fffe000000a7a80a7a40001 else 0xabfaea456855a9ff995a5140156aafff0a7da0a7a80032)) else (if g < 11 then (if g < 10 then 0x18485220cb63d0a7314b6b16f6bd8952d6d7be509526f7ad2a49d29398a0088431882218ca418c620a9600a7da0025 else 0x2072527513d024f35061b7cf3ce51450f5d865e85e6566933d024d1072853123cc38f38e41444f30a2892020c00c51440b2b70a9600046) else (if g < 12 then 0x88fd1ad468d2a1979b2dfc341e2e68951a34420e2a48a9a3868a552b5c98eaa56a5095185800f2860b2248ad0275c9d729426d02358c99af0efca0b2b702f7 else 0x6d6b927a5d482500061e3456575e7672798182837361717b80826166556d14e190efca06d8))))
private def sampleWord24 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0xb76efdcb35305fbb8b4e5bf5a33d8ae5d334a9911f50d572d6a64f9b30503010a50c88245c8a24a9120c362c81e5470e0a1a4559f003124e056fb0000004e7 else (if g < 2 then 0x71e6d865455035130a30c28b4d761850c3860c02061c62484d85cd6e2a299f2a28bb0c689ebc709257e49707138b29180640e056fb0186 else 0x739cf8356a5b1aa5252729ce84252c5318a4a96841ca700841388a428c0232108645cf9468b635ad066040640e00d5)) else (if g < 4 then 0x92c96371a6da65229024a6d36e491c95b9222924d4bf44e506640066040053 else (if g < 5 then 0x49249229124124025129269b68a2526922926e38da69229106656066400013 else 0xffffc0000000000006657066560001))) else (if g < 9 then (if g < 7 then 0x6657066570000 else (if g < 8 then 0x55556aaaaaaaaaaaaa5555000000000006659066570002 else 0x2a46d36db49249265104140800945249348904924a49249106678066590013)) else (if g < 11 then (if g < 10 then 0xb9486797766855630121456678aa9ccaabbdcdcededffdcb9999aacaabbabccc067600667800c4 else 0xa208821531cc6318462d8e4c1e942d4c6316f73dac6bd684a08252d6c531f0849c8419084a46706d47067600075) else (if g < 12 then 0x3491000d52940ca70d96f7d87dfceab25ae8a72c2cb76d33e329f2c2a79c99b69e9208e185d8db760aaba2186082489c092e906d4701c6 else 0x17c36a994141cb573c5c7821a2c64285183430b0a0021c529d82f0cd0c092e902f7))))
private def sampleWord25 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x5b666c6862524b4e4b485b5756574b4b52515246464a414250645d43290f0f161412000c0b192b201e22181b131d393950545b6d7278677994949a9290615e4c057350000004c8 else (if g < 2 then 0x40a1cc20928620c20908018928f2ce5d85a171f7dc4d539134b20734820b2d45d74943462423523cf30f28d5d935838c064340573500c6 else 0x87888887a9a96789a8a8a943320025368877523458ddec6b5648731177c867670661a064340074)) else (if g < 4 then 0x69b6d249349b6db6da20824a4d369372c96efa4b76976d1b0664b0661a0033 else (if g < 5 then 0x6db6926db7246db6db7236934e36db40025224925249a6da066670664b0023 else 0x6667066670000))) else (if g < 9 then (if g < 7 then 0x6667066670000 else (if g < 8 then 0xf87ff8000000000006669066670001 else 0x49b29229204149271c9756d34da20924a48949248a49249206687066690023)) else (if g < 11 then (if g < 10 then 0x2247647998ac998abb9bdaa997a77789799976424331001121113233211221010676d066870014 else 0x1c82cc3cc3040c60cb20200310338e3092082cf4d765a7208217216d645040f2c820620a2cb2061482cc34a30a20620606d6e0676d0066) else (if g < 12 then 0x4402d02876625569e79a56e59946a99ded136470514947637d645a44a48f10e55a5153d72106994ce6155916a3858392092f906d6e0126 else 0x33eda155e3064f11032000b1660d5e457b92352cfab36ccd776670ccf3092f90677))))
private def sampleWord26 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x66ad3ac70c5cad5278899322c3000800082081c5933234d2b5ec571c1e4cb1f54f23b43a44685228549d4acd3974cb5dcaa10203a6eda1410580d000000417 else (if g < 2 then 0x4d669a6dc55a7dd7595125d78a79ab8a89ead7be2aa6b95f6dd61565881c8e7c32c2c7547997987df51671f4092c03d3065120580d0136 else 0x39ca529ce74a0e7318c72908428ca5298e74a98a535cf7cf178c62d6b52b52cea28441014843192406714065120045)) else (if g < 4 then 0x96492b6e36dc96d8d249c8da49c4494924482c95246ecb1b0675c067140033 else (if g < 5 then 0x4924924db6dc8d26db4d26e39658db6dc6d149a488249049067720675c0013 else 0x6772067720000))) else (if g < 9 then (if g < 7 then 0xffff80000000000006773067720001 else (if g < 8 then 0x55556aaaaaaaaaaaaaaaa9500000000006775067730002 else 0x15a9686050666916614000005401540006793067750002)) else (if g < 11 then (if g < 10 then 0x23261256476ab8866641001123434332121112111012211011222210023343300687a067930004 else 0x1945922c900545d7e79a19219638db7608a38658a27dd61b5d34d14d848f31138e38a2cd30a24b28d30b2cb18514210306e410687a0036) else (if g < 12 then 0x68dd01e48483922e30012082c3084c68f9c509d28f32898304ca4d1b4a80f9e3880d9a486d22a549512a4ec95b384f9e4182f9e3968b98310938806e410317 else 0x10a112449a7748cd113aa10a57eed0c176d4a162a3018010207a10cce6093880217))))
private def sampleWord27 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x2a509143478db158b931a447cc9a4874b2264bd72b4cc663d911a5d3a352fd6a186bbf7526bbe8d120cb5ebd120003059956759a328c4d9505764000000157 else (if g < 2 then 0x2c54a15306cfa03454da0408512a56c58b366d9bb86ed1ab66eddcc07efa040810223f87162457ad9d4684f57253a9cf1e265cd222a0089106475057640117 else 0x40118e84ad6c5b5f19c5ce83dae7c5ee6bd8930c6000cc6329284256a5a92532063320e3215010667d064750015)) else (if g < 4 then 0xb2db2492592dd74b75b6ed648e4bbc965da34082e368a6dc066b00667d0043 else (if g < 5 then 0x6db6db6e36924db723925b6b69148925124000924a492492066c3066b00023 else 0x66c3066c30000))) else (if g < 9 then (if g < 7 then 0x66c3066c30000 else (if g < 8 then 0xaaa55500015555555555555555555555066c6066c30012 else 0x2926db725975b6db6b91cb6c68800129269249b6db691249066e8066c60013)) else (if g < 11 then (if g < 10 then 0x8820188e839ce429ce619d296bdef7c60f946538ca2f7bdef73d4b52daa4a54b418a51882108820067bb066e80005 else 0x65944828f0c220a38c65471751140e14810018c30e4184cc4da71c7de6134d759a82079c65755a69e75c79c5996d96dd06d92067bb01d6) else (if g < 12 then 0x75a6da7a2726a36fbdbaab279f5f2b864ada8dac64c74ab5d1c85675c55881d4892cd2480084d459660c30e5544946570929c06d920176 else 0x1428754a6cb7306d4688e17bd3c34400167cb0e326d7292a78ca80ccb00929c0287))))
private def sampleWord28 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x283cd1310003860a794274695cb17cf59af62c193682fdab676e1e3d755b049992e13d7725b457775b337ee972f44514b282ad3c39b86b2005755000000207 else (if g < 2 then 0x61a6de75e8227de6555104d138f4103810c00861c818a4135576da7e4aa5db6cf1be89a696965855c81a7166d44915d506471057550156 else 0x4a92851d0631d2a4a52a72d472192b6292a5990a635493148448c001156a4b54a7be4d6290442dcb0666d0647100b5)) else (if g < 4 then 0x4343432334333333333454455556532110001221100011234434557788898773066ad0666d0034 else (if g < 5 then 0x2492492492524924d34dc7258d1440252440248048001000066c7066ad0003 else 0x66c7066c70000))) else (if g < 9 then (if g < 7 then 0x66c7066c70000 else (if g < 8 then 0xe956aaaa550555555555aaaaaaaaaaaa066ce066c70022 else 0x6924526e392571a4482482514936e392496d92496db6491b066e6066ce0033)) else (if g < 11 then (if g < 10 then 0x48ce541c6230c20084664ad8c7be118c9f27b56b6318b52d4a51d094294a4294b4ad6c6316a52107067c0066e60075 else 0x4d94d13906155566cd4536dc7e16db7585935d03883892c818518920300930d31259a59b65c71b6dc6d55da69b6d965906daf067c00196) else (if g < 12 then 0xdaee75a666dd9a5cadb37ef88617a76dd8d93c018918c20c20431b6ee8a6a689e3a625dc6db6584d665b7216977a5a6c092de06daf02c6 else 0xf2d505021a8b421353e7c7002a0cdb458e60c27eb8a09102ce9e0cd3d092de01e7))))
private def sampleWord29 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x617c7d6d72796d6d70767f7975736a666c6b768784829888847d695a463c364d42342329140d0d02000e1415241a181b433a4d53545954606a6c7c7b71767c6e056fe0000006e8 else (if g < 2 then 0xbedc2cb6ca6db6dc2fb299a07df89a65e81f8679a8a607dfaa28a169b75459018100114745445159e89e667aedcfdeab063ed056fe02b6 else 0x941cf94a4e83dcc6c1d0945ee620ea6b16b62d49535cf7ca308ca516a96a320a82a12a288083a9f0065d6063ed0105)) else (if g < 4 then 0x8988888867766777454456456345662223101233335654544656667879a88b9806617065d60084 else (if g < 5 then 0xb6db6dbb6d6edb6fbedecb6ddad8db9132882526e392c9640662d066170043 else 0x662d0662d0000))) else (if g < 9 then (if g < 7 then 0xfe000000000000000662e0662d0001 else (if g < 8 then 0x4155555a555555001555555555555555066330662e0012 else 0xda496449904a6da4d129b924965924adc924b6db6edb6db606651066330063)) else (if g < 11 then (if g < 10 then 0xad9788ac8996633348322145555442001234555112465786678aa9898a999a9a067370665100a4 else 0x900541c832100c52dd5b3d2b3b2548b92a4b52318425120c1190ac82df17ad517b1484254e6254906d0e067370095) else (if g < 12 then 0x8ec0e1e3c88f1738a4b8c0004189343cca260dd92a58dda416a6d1a94c50da04ca592a40716b47111f4368ddcbe910da3a7cd99397af1c2f0928006d0e02f7 else 0x29cb7ea461d52a0d8022916b35efd9a844b603a852e0c59952ad30cc26092800537))))
private def sampleWord30 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x3c48c0e141890e0c0028b1a0c11228add3c588ce29771abcea90a4bc951141a4a455be6ee9c3174d15538afecc38b124b666946122434f1a057a40000001a7 else (if g < 2 then 0x40c24718b34f4d44d66d130e40d31038c48f49a7996d659986792275b34700a18e2842cd4165934d645659985465854d064b4057a400d6 else 0x5b56d5b1ed7318b6bd8b5b126290c8214c84a16e83dee849ca5b9a72900628d6b3b1ca5a96b5a949066aa064b40095)) else (if g < 4 then 0x2332334454545555666667887896755556534434445765554566433445222011066ed066aa0014 else (if g < 5 then 0x2492482002492494524936e38e468924928925371b6924400670b066ed0003 else 0xfff00000000000000670c0670b0001))) else (if g < 9 then (if g < 7 then 0x670c0670c0000 else (if g < 8 then 0x5565555556aaa95555540000000000000670f0670c0002 else 0x8aaa956a56a81595994455556aabeaaa0672e0670f0022)) else (if g < 11 then (if g < 10 then 0x77678677486997799a9663103246565788988445645434677789866677777786068060672e0064 else 0xa5a51a4629110a940cc721d8e446549c23aac64d83586088e5308073116c831ad84b18b4eb3a5a9106dcd068060115) else (if g < 12 then 0x7914d9b3eb4c8d002018d08543981e3cca0346848b0844f142060f1e4e993b270d5ec27f0a542977694a993eacb913a2cb95265509b15c3a0935106dcd03a7 else 0xceacf4bbb8e28f596383bcace9f5804060d64126989b30ccb5093510336))))
private def sampleWord31 (g : ℕ) : ℕ := (if g < 6 then (if g < 3 then (if g < 1 then 0x304c20010445124aa8a1b346512250a583676d5eb48b0e3c8b34e858aee9537957304f7ed67d0b15f6d79b5ae489386c5c8959aab54d0a93057ce000000137 else (if g < 2 then 0x51248c3cf3cc44d2cb1840881c62001494ce2ca3114993d138e24514934e14d29230b3c831d65e819af1aa679a24c21606528057ce0166 else 0x418e220c6200002114c4319094ad294b1aa525074a5273a0eb62ce5298a719d08425ad8b90c6a9670670e065280075)) else (if g < 4 then 0x49244a29371b9246d949b95a4e36dc92496dffefe82e395a0674c0670e0023 else (if g < 5 then 0x24924804800124945249149b7258e369371b649209248000067620674c0003 else 0xffffffffc000000006763067620001))) else (if g < 9 then (if g < 7 then 0x6763067630000 else (if g < 8 then 0x4556a5a55005500000005540000000000676a067630002 else 0x4996d249c4e5b6db24b1b24a4490002512492000002492490678f0676a0013)) else (if g < 11 then (if g < 10 then 0x2948210c465318e6316d7c1ee73def739ab5314a5296a418a41906108c00084210804310863194a5068630678f0055 else 0x6ca95a4ed36a56c73dec6294c794a3124c041d52962b594dee846549d20f7be2f8b9f0846349d2b306e12068630135) else (if g < 12 then 0x1c696b5990e75081120c46cc15293e750af7f1dd3c64b99c184b982950bd72e567111c182c50f2844a1038586060c2840004080811c3048b093ae06e1200b7 else 0x1727324c580164d5c26cd5abe82ea8cb8156b429ea9cba62bdc2e0cdb3093ae02e7))))
private def sampleWord (t g : ℕ) := (if t < 16 then (if t < 8 then (if t < 4 then (if t < 2 then (if t < 1 then sampleWord0 g else sampleWord1 g) else (if t < 3 then sampleWord2 g else sampleWord3 g)) else (if t < 6 then (if t < 5 then sampleWord4 g else sampleWord5 g) else (if t < 7 then sampleWord6 g else sampleWord7 g))) else (if t < 12 then (if t < 10 then (if t < 9 then sampleWord8 g else sampleWord9 g) else (if t < 11 then sampleWord10 g else sampleWord11 g)) else (if t < 14 then (if t < 13 then sampleWord12 g else sampleWord13 g) else (if t < 15 then sampleWord14 g else sampleWord15 g)))) else (if t < 24 then (if t < 20 then (if t < 18 then (if t < 17 then sampleWord16 g else sampleWord17 g) else (if t < 19 then sampleWord18 g else sampleWord19 g)) else (if t < 22 then (if t < 21 then sampleWord20 g else sampleWord21 g) else (if t < 23 then sampleWord22 g else sampleWord23 g))) else (if t < 28 then (if t < 26 then (if t < 25 then sampleWord24 g else sampleWord25 g) else (if t < 27 then sampleWord26 g else sampleWord27 g)) else (if t < 30 then (if t < 29 then sampleWord28 g else sampleWord29 g) else (if t < 31 then sampleWord30 g else sampleWord31 g)))))
def countData (t i : ℕ) : ℕ :=
  let g := i/64
  let word := sampleWord t g
  let bits := word &&& 15
  let low := (word >>> 16) % 2^20
  let high := (word >>> 36) % 2^20
  let start := cutAt (64*g)
  let stop := cutAt (min 797 (64*(g+1)))
  low+(high-low)*(cutAt i-start)/(stop-start)+
    ((word >>> (56+bits*(i%64))) % 2^bits) - ((word >>> 4) &&& 4095)

def rowOf (t : ℕ) : ℕ × ℕ := (
  if t<8 then 1 else if t<16 then 2 else if t<24 then 3 else 5,
  match t%8 with
  | 0 => 1 | 1 => 7 | 2 => 11 | 3 => 13 | 4 => 17 | 5 => 19 | 6 => 23 | _ => 29)

theorem all_eq : Indexed.all = primeList := all_sorted.eq_of_mem_iff list_span.ordered
  (fun p => (all_span.mem p).trans (list_span.mem p).symm)

def fastMask (w : ℕ × ℕ) :=
  let S := blocks w*32
  let a := first w.1 w.2
  let ps := Indexed.slicePrimes 7 (bound w.1)
  if w.1=1 then
    let ns := Indexed.slicePrimes (X/Bmax) Bmax
    once a S (group 160 ps) ||| bitmapUnion (fun p => bitmapUnion (fun q => slot a S (p*q)) ns) ns
  else clear (2^S-1) (unionHits a S ps)
theorem fastMask_eq (w : ℕ × ℕ) : fastMask w=totalMask w := by
  have hb : 7 ≤ bound w.1 ∧ bound w.1 ≤ 212991 := by unfold bound; split_ifs <;> decide
  simp only [fastMask, Indexed.slicePrimes_eq (by decide : 0<7) hb.1 hb.2,
    Indexed.slicePrimes_eq (by decide : 0<X/Bmax) (by decide : X/Bmax≤Bmax)
      (by decide : Bmax≤212991), all_eq,totalMask,rowMask,Nat.mul_zero,Nat.add_zero]
  split_ifs with h
  · simp [bound,h,semimask,groups,bandPrimes,bothSmall,narrow]
  · rfl

def rowValid (t : ℕ) :=
  let w := rowOf t
  let mask := fastMask w
  let sums := Vector.buffer (blocks w) mask
  Wheel.allBlock (fun i => if 798 ≤ i then true else
    decide (Vector.tabPrefix mask sums (length w (cutAt i)) = countData t i)) 10 0

theorem rowValid_sound {t : ℕ} (ok : rowValid t=true) {i : ℕ} (hi : i<798) :
    rowCount (rowOf t) (cutAt i)=countData t i := by
  unfold rowValid at ok
  have h := Wheel.allBlock_spec _ _ _ ok i (by omega) (by omega)
  simp only [if_neg (by omega : ¬798 ≤ i),decide_eq_true_eq,fastMask_eq] at h
  exact h

end OMA.SemiprimeSeven.Band

namespace OMA.SemiprimeSeven.Band
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row0 : rowValid 0=true := by decide +kernel
end OMA.SemiprimeSeven.Band

namespace OMA.SemiprimeSeven.Band
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row1 : rowValid 1=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row2 : rowValid 2=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row3 : rowValid 3=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row4 : rowValid 4=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row5 : rowValid 5=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row6 : rowValid 6=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row7 : rowValid 7=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row8 : rowValid 8=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row9 : rowValid 9=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row10 : rowValid 10=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row11 : rowValid 11=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row12 : rowValid 12=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row13 : rowValid 13=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row14 : rowValid 14=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row15 : rowValid 15=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row16 : rowValid 16=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row17 : rowValid 17=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row18 : rowValid 18=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row19 : rowValid 19=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row20 : rowValid 20=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row21 : rowValid 21=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row22 : rowValid 22=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row23 : rowValid 23=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row24 : rowValid 24=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row25 : rowValid 25=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row26 : rowValid 26=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row27 : rowValid 27=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row28 : rowValid 28=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row29 : rowValid 29=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row30 : rowValid 30=true := by decide +kernel
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem row31 : rowValid 31=true := by decide +kernel
end OMA.SemiprimeSeven.Band

namespace OMA.SemiprimeSeven.Band
open Medium OMA.S_oeis_a357741 Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
def baseRank := 6381077155
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
def rankAt (i : ℕ) := baseRank+delta i
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
def four : Finset ℕ := {6384425461,6384425521,6384425569,6384425647}

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
def tableOK (i : ℕ) : Bool := if i<798 then
  decide (X ≤ cutAt i ∧ cutAt i ≤ Y ∧ ∑ t ∈ range 32, countData t i = delta i) else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
def intervalOK (i : ℕ) : Bool := if i<797 then
  let u := cutAt i
  let v := cutAt (i+1)
  decide (u<v ∧ (v<7*rankAt i ∨ 7*rankAt (i+1) ≤ u ∨
    (v=u+1 ∧ (v%7 ≠ 0 ∨ 7*rankAt (i+1) ≠ v ∨ v/7 ∈ four ∨ (v/7).gcd 9870 ≠ 1)))) else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem totals : Wheel.allBlock tableOK 10 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem intervals : Wheel.allBlock intervalOK 10 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem row_image : (range 32).image rowOf=rows := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem row_inj : Set.InjOn rowOf ↑(range 32) := by
  have h : ∀ i : Fin 32, ∀ j : Fin 32, rowOf i.val = rowOf j.val → i.val=j.val := by decide +kernel
  intro i hi j hj he
  exact h ⟨i,mem_range.mp hi⟩ ⟨j,mem_range.mp hj⟩ he

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem certified_cut (hX : semiprimeIndex X = baseRank) (checks : ∀ t < 32, rowValid t = true)
    (i : ℕ) (hi : i<798) : semiprimeIndex (cutAt i) = rankAt i := by
  have ok := Wheel.allBlock_spec _ _ _ totals i (by omega) (by omega)
  simp only [tableOK,if_pos hi,decide_eq_true_eq] at ok
  rw [interval_rank ok.1,hX,←row_image,sum_image (fun i hi j hj => row_inj hi hj)]
  unfold rankAt
  apply congrArg (baseRank+·)
  rw [← ok.2.2]
  apply sum_congr rfl
  intro t ht
  have hm : rowOf t ∈ rows := row_image ▸ mem_image_of_mem _ ht
  exact (rowCount_spec hm ok.2.1).symm.trans (rowValid_sound (checks _ (mem_range.mp ht)) hi)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem original (hX : semiprimeIndex X=baseRank) (checks : ∀ t < 32, rowValid t=true) :
    OMA.R_oeis_a357741_R2_H2_R1.H2 := by
  intro q hq hlo hhi heq
  have start : cutAt 0 = X := by decide +kernel
  have stop : cutAt 797 = Y := by decide +kernel
  have pos : X < 7*q := by change 44666835096 < 7*q; omega
  have scan (k : ℕ) (hk : k ≤ 797) : 7*q ≤ cutAt k → q ∈ four := by
    induction k with
    | zero => rw [start]; omega
    | succ k ih =>
      intro top
      by_cases h : 7*q ≤ cutAt k
      · exact ih (by omega) h
      have ok := Wheel.allBlock_spec _ _ _ intervals k (by omega) (by omega)
      simp only [intervalOK,if_pos (by omega : k<797),decide_eq_true_eq] at ok
      rcases ok.2 with left|right|⟨single,exception⟩
      · have hl := rank_increases (show cutAt k ≤ 7*q by omega)
        rw [certified_cut hX checks k (by omega),heq] at hl
        omega
      · have hu := rank_increases top
        rw [certified_cut hX checks (k+1) (by omega),heq] at hu
        omega
      · have tr : cutAt (k+1) = 7*q := by omega
        have er := certified_cut hX checks (k+1) (by omega)
        rw [tr,heq] at er
        rw [tr] at exception
        have cop : q.Coprime 9870 := hq.coprime_iff_not_dvd.mpr (fun hd =>
          (show ¬ q ≤ 9870 by omega) (Nat.le_of_dvd (by decide) hd))
        simpa [← er,show q.gcd 9870=1 from cop] using exception
  exact scan 797 le_rfl (stop ▸ hhi)

end OMA.SemiprimeSeven.Band

namespace OMA.SemiprimeSeven.Cube
theorem highRanks (i : ℕ) (hi : i<135) : Anchor.highData i=(Medium.X/Indexed.point i).primeCounting := by
  apply row_sound hi
  by_cases h1 : i < 1
  · have h : i=0 := by omega
    exact h ▸ part0
  by_cases h3 : i < 3
  · exact Wheel.allBlock_spec _ _ _ part1 i (by omega) (by omega)
  by_cases h4 : i < 4
  · have h : i=3 := by omega
    exact h ▸ part3
  by_cases h6 : i < 6
  · exact Wheel.allBlock_spec _ _ _ part4 i (by omega) (by omega)
  by_cases h8 : i < 8
  · exact Wheel.allBlock_spec _ _ _ part6 i (by omega) (by omega)
  by_cases h10 : i < 10
  · exact Wheel.allBlock_spec _ _ _ part8 i (by omega) (by omega)
  by_cases h12 : i < 12
  · exact Wheel.allBlock_spec _ _ _ part10 i (by omega) (by omega)
  by_cases h20 : i < 20
  · exact Wheel.allBlock_spec _ _ _ part12 i (by omega) (by omega)
  by_cases h24 : i < 24
  · exact Wheel.allBlock_spec _ _ _ part20 i (by omega) (by omega)
  by_cases h25 : i < 25
  · exact Wheel.allBlock_spec _ _ _ part24 i (by omega) (by omega)
  by_cases h26 : i < 26
  · have h : i=25 := by omega
    exact h ▸ part25
  by_cases h34 : i < 34
  · exact Wheel.allBlock_spec _ _ _ part26 i (by omega) (by omega)
  by_cases h42 : i < 42
  · exact Wheel.allBlock_spec _ _ _ part34 i (by omega) (by omega)
  by_cases h50 : i < 50
  · exact Wheel.allBlock_spec _ _ _ part42 i (by omega) (by omega)
  by_cases h58 : i < 58
  · exact Wheel.allBlock_spec _ _ _ part50 i (by omega) (by omega)
  by_cases h66 : i < 66
  · exact Wheel.allBlock_spec _ _ _ part58 i (by omega) (by omega)
  by_cases h74 : i < 74
  · exact Wheel.allBlock_spec _ _ _ part66 i (by omega) (by omega)
  by_cases h82 : i < 82
  · exact Wheel.allBlock_spec _ _ _ part74 i (by omega) (by omega)
  by_cases h90 : i < 90
  · exact Wheel.allBlock_spec _ _ _ part82 i (by omega) (by omega)
  by_cases h98 : i < 98
  · exact Wheel.allBlock_spec _ _ _ part90 i (by omega) (by omega)
  by_cases h106 : i < 106
  · exact Wheel.allBlock_spec _ _ _ part98 i (by omega) (by omega)
  by_cases h114 : i < 114
  · exact Wheel.allBlock_spec _ _ _ part106 i (by omega) (by omega)
  by_cases h122 : i < 122
  · exact Wheel.allBlock_spec _ _ _ part114 i (by omega) (by omega)
  by_cases h126 : i < 126
  · exact Wheel.allBlock_spec _ _ _ part122 i (by omega) (by omega)
  by_cases h128 : i < 128
  · exact Wheel.allBlock_spec _ _ _ part126 i (by omega) (by omega)
  by_cases h129 : i < 129
  · exact Wheel.allBlock_spec _ _ _ part128 i (by omega) (by omega)
  by_cases h130 : i < 130
  · have h : i=129 := by omega
    exact h ▸ part129
  by_cases h134 : i < 134
  · exact Wheel.allBlock_spec _ _ _ part130 i (by omega) (by omega)
  exact Wheel.allBlock_spec _ _ _ part134 i (by omega) (by omega)
end OMA.SemiprimeSeven.Cube

namespace OMA.SemiprimeSeven.Band
theorem allRows (t : ℕ) (ht : t<32) : rowValid t=true := by
  match t with
  | 0 => exact row0
  | 1 => exact row1
  | 2 => exact row2
  | 3 => exact row3
  | 4 => exact row4
  | 5 => exact row5
  | 6 => exact row6
  | 7 => exact row7
  | 8 => exact row8
  | 9 => exact row9
  | 10 => exact row10
  | 11 => exact row11
  | 12 => exact row12
  | 13 => exact row13
  | 14 => exact row14
  | 15 => exact row15
  | 16 => exact row16
  | 17 => exact row17
  | 18 => exact row18
  | 19 => exact row19
  | 20 => exact row20
  | 21 => exact row21
  | 22 => exact row22
  | 23 => exact row23
  | 24 => exact row24
  | 25 => exact row25
  | 26 => exact row26
  | 27 => exact row27
  | 28 => exact row28
  | 29 => exact row29
  | 30 => exact row30
  | 31 => exact row31
  | n+32 => omega
end OMA.SemiprimeSeven.Band

namespace OMA.SemiprimeSeven.Band
open OMA.S_oeis_a357741 Medium

private theorem semiprime_of_jump {n : ℕ} (h : semiprimeIndex n < semiprimeIndex (n+1)) :
    IsSemiprime (n+1) := by
  by_contra hno
  have same : {m : ℕ | m ≤ n+1 ∧ IsSemiprime m} = {m : ℕ | m ≤ n ∧ IsSemiprime m} := by
    ext m
    change (m ≤ n+1 ∧ IsSemiprime m) ↔ (m ≤ n ∧ IsSemiprime m)
    constructor
    · rintro ⟨hm,hs⟩
      have ne : m ≠ n+1 := fun e => hno (e ▸ hs)
      exact ⟨by omega,hs⟩
    · exact fun ⟨hm,hs⟩ => ⟨by omega,hs⟩
  exact (Nat.ne_of_lt h) (congrArg Set.ncard same).symm

private theorem prime_of_seven {q : ℕ} (h : IsSemiprime (7*q)) : q.Prime := by
  obtain ⟨r,s,hr,hs,he⟩ := h
  have seven : (7:ℕ).Prime := by decide
  have hd : 7 ∣ r*s := he ▸ dvd_mul_right _ _
  rcases seven.dvd_mul.mp hd with hd | hd
  · have h7 := (Nat.prime_dvd_prime_iff_eq seven hr).mp hd
    subst r
    exact (Nat.eq_of_mul_eq_mul_left (by decide : 0<7) he) ▸ hs
  · have h7 := (Nat.prime_dvd_prime_iff_eq seven hs).mp hd
    subst s
    rw [Nat.mul_comm r 7] at he
    exact (Nat.eq_of_mul_eq_mul_left (by decide : 0<7) he) ▸ hr

/-- The consecutive cutpoints also certify that all four candidates attain their rank. -/
theorem candidates_attain (hX : semiprimeIndex X = baseRank) (checks : ∀ t < 32, rowValid t = true)
    {q : ℕ} (hq : q ∈ four) :
    q.Prime ∧ 44666835097 ≤ 7*q ∧ 7*q ≤ 44714948774 ∧ semiprimeIndex (7*q) = q := by
  have witness : ∃ i < 797, cutAt i+1 = 7*q ∧ cutAt (i+1) = 7*q ∧
      rankAt i < q ∧ rankAt (i+1) = q ∧ 44666835097 ≤ 7*q ∧ 7*q ≤ 44714948774 := by
    simp only [four,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨347, by decide +kernel⟩
    · exact ⟨385, by decide +kernel⟩
    · exact ⟨446, by decide +kernel⟩
    · exact ⟨481, by decide +kernel⟩
  obtain ⟨i,hi,hprev,hnow,lt,eq,lo,up⟩ := witness
  have a := certified_cut hX checks i (by omega)
  have b := certified_cut hX checks (i+1) (by omega)
  rw [hnow,eq] at b
  have jump : semiprimeIndex (cutAt i) < semiprimeIndex (cutAt i+1) := by
    rw [a,hprev,b]
    exact lt
  have hs := semiprime_of_jump jump
  rw [hprev] at hs
  exact ⟨prime_of_seven hs,lo,up,b⟩

end OMA.SemiprimeSeven.Band

namespace OMA.SemiprimeSeven.Band
open OMA.S_oeis_a357741

/-- The four indices listed by Brown are exactly the prime solutions in the quotient-seven window. -/
theorem window_iff (q : ℕ) :
    (q.Prime ∧ 44666835097 ≤ 7*q ∧ 7*q ≤ 44714948774 ∧ semiprimeIndex (7*q) = q) ↔
      q ∈ four := by
  have left := Anchor.anchor_sound Cube.highRanks
  constructor
  · rintro ⟨pr,lo,up,eq⟩
    exact original left allRows q pr lo up eq
  · exact candidates_attain left allRows

end OMA.SemiprimeSeven.Band

/-- Brown's four quotient-seven candidates exhaust this closed rank window. -/
theorem OMA.solution : OMA.R_oeis_a357741_R2_H2_R1.H2 :=
  fun q pr lo up eq => (OMA.SemiprimeSeven.Band.window_iff q).mp ⟨pr,lo,up,eq⟩
