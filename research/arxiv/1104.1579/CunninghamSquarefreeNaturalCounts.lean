import CunninghamSquarefreeWaitingTime
import Mathlib.Analysis.Normed.Group.Tannery

/-! Ordinary prime proportions for squarefree Cunningham prefixes. -/
namespace CunninghamChain.NaturalCounts
open Filter Finset Topology

/-- Number of primes up to the inclusive cutoff satisfying P. -/
noncomputable def primeCount (P : ℕ → Prop) (X : ℕ) : ℕ := by
  classical exact (X.primesLE.filter P).card

private theorem primeCount_card (P : ℕ → Prop) [DecidablePred P] (X : ℕ) :
    primeCount P X = (X.primesLE.filter P).card := by
  unfold primeCount
  congr 1
  ext n
  simp

private theorem primeCount_mono {P Q : ℕ → Prop} (h : ∀ p, P p → Q p) (X : ℕ) :
    primeCount P X ≤ primeCount Q X := by
  classical
  simp only [primeCount_card]
  apply card_le_card
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1, h p (mem_filter.mp hp).2⟩

/-- Ordinary limiting proportion among primes up to X. -/
def HasProportion (P : ℕ → Prop) (c : ℝ) : Prop :=
  Tendsto (fun X => (primeCount P X : ℝ) / X.primeCounting) atTop (𝓝 c)

/-- Fixed-modulus prime equidistribution on the reduced classes. -/
def FixedProgressionCounts : Prop := ∀ (m a : ℕ), 0 < m → a.Coprime m → a < m →
  HasProportion (fun n => n % m = a) (1/(m.totient:ℝ))

/-- A finite union of reduced classes has natural prime proportion equal to its
cardinality divided by the totient. The prime-counting endpoint is inclusive. -/
theorem finite_class_proportion (hAP : FixedProgressionCounts) {m : ℕ} [NeZero m]
    (A : Finset (ZMod m)) (hunit : ∀ a ∈ A, IsUnit a) :
    HasProportion (fun n => (n : ZMod m) ∈ A) ((A.card : ℝ)/m.totient) := by
  classical
  have one (a : ZMod m) (ha : a ∈ A) :
      HasProportion (fun n => (n : ZMod m) = a) (1/(m.totient:ℝ)) := by
    have h := hAP m a.val (NeZero.pos _) ((ZMod.isUnit_iff_coprime _ _).mp (by simpa using hunit a ha)) a.val_lt
    have eq (n : ℕ) : n%m = a.val ↔ (n : ZMod m) = a := by
      rw [←ZMod.val_natCast]
      exact ⟨fun h => ZMod.val_injective m h,congrArg ZMod.val⟩
    simpa only [eq] using h
  have lim := tendsto_finsetSum A one
  have identity (X : ℕ) :
      (∑ a ∈ A, (primeCount (fun n => (n : ZMod m) = a) X : ℝ) / X.primeCounting) =
      (primeCount (fun n => (n : ZMod m) ∈ A) X : ℝ) / X.primeCounting := by
    rw [←sum_div]
    congr 1
    unfold primeCount
    norm_cast
    convert (sum_card_fiberwise_eq_card_filter X.primesLE A (fun n : ℕ => (n : ZMod m))) using 1 <;> congr 1
    · funext a
      congr 1
      ext n
      simp
    · ext n
      simp
  change Tendsto _ _ _
  convert lim.congr' (Eventually.of_forall identity) using 1
  simp [div_eq_mul_inv]

/-- Conversion of the unnormalized large-square sieve to a proportion of all
primes at each sufficiently large inclusive endpoint. -/
theorem large_square_proportion (scale :
    Tendsto (fun N : ℕ => (N.primeCounting:ℝ)*Real.log N/N) atTop (𝓝 1))
    (a : ℕ → ℕ) (D L : ℕ) (hL : 0<L) :
    ∀ᶠ X : ℕ in atTop,
      ((largeSquareClassPrimes a D L (X+1)).card : ℝ) / X.primeCounting ≤ 6528/(L:ℝ) := by
  have lower := scale.eventually_const_lt (by norm_num : (1/2:ℝ)<1)
  have sieve := (tendsto_add_atTop_nat 1).eventually (eventually_large_square_class_primes a D L hL)
  filter_upwards [lower,sieve,eventually_ge_atTop 2,Nat.tendsto_primeCounting.eventually_gt_atTop 0]
    with X low hi hx hp
  have xp : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have lp : (0:ℝ)<L := by exact_mod_cast hL
  have pp : (0:ℝ)<X.primeCounting := by exact_mod_cast hp
  change 1/2 < (X.primeCounting:ℝ)*Real.log X/X at low
  rw [lt_div_iff₀ xp] at low
  push_cast at hi
  have logle : Real.log (X:ℝ) ≤ Real.log ((X:ℝ)+1) :=
    Real.log_le_log xp (by linarith)
  have bound := (mul_le_mul_of_nonneg_left logle
    (Nat.cast_nonneg (α:=ℝ) (largeSquareClassPrimes a D L (X+1)).card)).trans hi
  have lg := Real.log_pos (by exact_mod_cast (show 1<X by omega) : (1:ℝ)<X)
  rw [div_le_div_iff₀ pp lp]
  apply (mul_le_mul_iff_left₀ lg).mp
  have simplified := (le_div_iff₀ lp).mp
    (show (largeSquareClassPrimes a D L (X+1)).card * Real.log X ≤ (1632*((X:ℝ)+1))/L by
      simpa only [mul_div_assoc] using bound)
  nlinarith only [simplified,low,show (2:ℝ)≤X by exact_mod_cast hx]

open SquarefreeDensity SquarefreeSeeds

/-- For a union of reduced classes the Dirichlet and ordinary prime proportions agree. -/
private theorem periodic_of_mass (hAP : FixedProgressionCounts) {m : ℕ} [NeZero m]
    (A : Finset (ZMod m)) (hu : ∀ r ∈ A, IsUnit r) (P : ℕ → Prop)
    (hrep : ∀ n, P n ↔ (n : ZMod m) ∈ A) {d : ℝ}
    (hd : HasPrimeMass {n | P n} d) : HasProportion P d := by
  have h := finite_crt_mass (ι:=Unit) (fun _ => m) (fun _ => NeZero.pos m)
    (fun _ _ h => False.elim (h (Subsingleton.elim ..))) (fun _ => A) (fun _ => hu)
  have h₁ : HasPrimeMass {n : ℕ | (n : ZMod m) ∈ A} ((A.card:ℝ)/m.totient) := by
    simpa using h
  have he : P = (fun n : ℕ => (n : ZMod m) ∈ A) := funext fun n => propext (hrep n)
  rw [he] at hd ⊢
  rw [tendsto_nhds_unique hd h₁]
  exact finite_class_proportion hAP A hu

/-- Sieve after imposing only the prime squares from Q and excluding prime divisors of its modulus. -/
def passesFiniteSieve (first : Bool) (Q : Finset ℕ) (k n : ℕ) : Prop :=
  ∀ q ∈ Q, ¬ q ∣ n ∧ ¬ q^2 ∣ prefixProduct first n k

private theorem passes_of_modEq (first : Bool) {Q : Finset ℕ} {m n t : ℕ}
    (hq : ∀ q ∈ Q, q^2 ∣ m) (h : n ≡ t [MOD m]) (k : ℕ) :
    passesFiniteSieve first Q k n → passesFiniteSieve first Q k t := by
  intro hn q hq'
  obtain ⟨hnq, hns⟩ := hn q hq'
  have hmod := h.of_dvd (hq q hq')
  have htq : ¬q ∣ t := (hmod.dvd_iff (dvd_pow_self q (by decide : 2 ≠ 0))).not.mp hnq
  have hnpos : 0<n := Nat.pos_of_ne_zero (fun e => hnq (e ▸ dvd_zero q))
  have htpos : 0<t := Nat.pos_of_ne_zero (fun e => htq (e ▸ dvd_zero q))
  have prod : prefixProduct first n k ≡ prefixProduct first t k [MOD q^2] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [prefixProduct,Nat.cast_prod]
    exact prod_congr rfl fun i _ => by rw [cast_term first hnpos,cast_term first htpos,
      (ZMod.natCast_eq_natCast_iff ..).mpr hmod]
  exact ⟨htq, (prod.dvd_iff (dvd_refl _)).not.mp hns⟩

/-- The exact finite square sieve uses the same local factors under ordinary prime counting. -/
theorem finite_prefix_proportion (hAP : FixedProgressionCounts) (first : Bool) (Q : Finset ℕ)
    (hq : ∀ q ∈ Q, q.Prime) (k : ℕ) :
    HasProportion (passesFiniteSieve first Q k) (∏ q ∈ Q, localFactor first q k) := by
  classical
  let m := ∏ q ∈ Q, q^2
  let : NeZero m := .of_pos (Finset.prod_pos (fun q h => pow_pos (hq q h).pos 2))
  let A := Finset.univ.filter (fun x : ZMod m => passesFiniteSieve first Q k x.val)
  have dv (q : ℕ) (h : q ∈ Q) : q^2 ∣ m := Finset.dvd_prod_of_mem (fun v => v^2) h
  have hu (r : ZMod m) (hr : r ∈ A) : IsUnit r := by
    rw [← ZMod.natCast_zmod_val r, ZMod.isUnit_iff_coprime]
    change r.val.Coprime (∏ q ∈ Q, q^2)
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq'
    exact ((hq q hq').coprime_iff_not_dvd.mpr (((mem_filter.mp hr).2 q hq').1)).symm.pow_right 2
  apply periodic_of_mass hAP A hu _ _ (finite_prefix_mass first Q hq k)
  intro n
  simp only [A,mem_filter,mem_univ,true_and,ZMod.val_natCast]
  exact ⟨passes_of_modEq first dv (Nat.mod_modEq n m).symm k,
    passes_of_modEq first dv (Nat.mod_modEq n m) k⟩

private theorem order_exceeds_length {q : ℕ} (hq : q.Prime) (h2 : 2<q) {k : ℕ} (hbig : 2^k<q) :
    k < orderOf (2 : ZMod q) := by
  let : Fact q.Prime := ⟨hq⟩
  let d := orderOf (2 : ZMod q)
  have hfin : (2 : ZMod q)^(q-1)=1 := ZMod.pow_card_sub_one_eq_one (by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 q).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) h2))
  have hd : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨q-1,by omega,hfin⟩)
  by_contra! h
  have hl := (Nat.pow_le_pow_right (by decide : 0<2) h).trans_lt hbig
  have he : 2^d ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff ..).mp (by
    push_cast; exact pow_orderOf_eq_one _)
  exact (one_lt_pow₀ (by decide : 1<(2:ℕ)) hd.ne').ne' (he.eq_of_lt_of_lt hl hq.one_lt)

private noncomputable def tailClass (first : Bool) (k L X : ℕ) (i : Fin k) : Finset ℕ :=
  largeSquareClassPrimes (fun q => root first (q^2) i.val % q^2) (2^(k+1)) L (X+1)

private theorem omitted_site (first : Bool) {L k p X : ℕ} (hL : 2^k+2 ≤ L)
    (hp : p.Prime) (hpX : p ≤ X) (hin : passesFiniteSieve first L.primesLE k p)
    (hb : ¬ Squarefree (prefixProduct first p k)) :
    ∃ i : Fin k, p ∈ tailClass first k L X i := by
  rw [Nat.squarefree_iff_prime_squarefree] at hb
  push Not at hb
  obtain ⟨q,hq,hq2⟩ := hb
  have hsq : q^2 ∣ prefixProduct first p k := by simpa [sq] using hq2
  have high : L < q := lt_of_not_ge fun h => (hin q (Nat.mem_primesLE.mpr ⟨h,hq⟩)).2 hsq
  have h2 : 2<q := by have := pow_pos (by decide : 0 < (2:ℕ)) k; omega
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨i,hi,_,hrep | ht⟩ := (square_dvd_chain_prefix_iff first h2 hp.pos k).mp hsq
  · have := order_exceeds_length hq h2 (by omega : 2^k<q)
    omega
  · have hik := hi.trans_le (min_le_left ..)
    have hl := term_bounds first hp.pos i
    have hs : q^2 ≤ 2^(k+1)*(X+1) := calc
      q^2 ≤ term first p i := Nat.le_of_dvd hl.1 ht
      _ ≤ 2^i*(p+1) := by omega
      _ ≤ 2^k*(X+1) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hik.le) (by omega)
      _ ≤ 2^(k+1)*(X+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    have ho := ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)).pow_right 2
    refine ⟨⟨i,hik⟩,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,q,?_,high,?_⟩⟩
    · exact Nat.mem_primesLE.mpr ⟨Nat.le_sqrt'.mpr hs,hq⟩
    · exact (root_iff first hp.pos ho i).mp ht

private theorem cutoff_counts (first : Bool) {k L : ℕ} (hL : 2^k+2≤L) (X : ℕ) :
    let good := fun p => Squarefree (prefixProduct first p k)
    let pass := passesFiniteSieve first L.primesLE k
    primeCount pass X ≤ primeCount good X + ∑ i : Fin k, (tailClass first k L X i).card ∧
    primeCount good X ≤ primeCount pass X + (L+1) := by
  classical
  let good := X.primesLE.filter (fun p => Squarefree (prefixProduct first p k))
  let pass := X.primesLE.filter (passesFiniteSieve first L.primesLE k)
  let tails := univ.biUnion (tailClass first k L X)
  have low : pass ⊆ good ∪ tails := by
    intro p h
    obtain ⟨hX,hs⟩ := mem_filter.mp h
    by_cases hg : Squarefree (prefixProduct first p k)
    · exact mem_union_left _ (mem_filter.mpr ⟨hX,hg⟩)
    · obtain ⟨i,hi⟩ := omitted_site first hL (Nat.prime_of_mem_primesLE hX)
        (Nat.le_of_mem_primesLE hX) hs hg
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)
  have high : good ⊆ pass ∪ range (L+1) := by
    intro p h
    obtain ⟨hX,hg⟩ := mem_filter.mp h
    by_cases hsmall : p≤L
    · exact mem_union_right _ (mem_range.mpr (by omega))
    · apply mem_union_left
      refine mem_filter.mpr ⟨hX,fun q hq => ⟨?_,?_⟩⟩
      · intro dv
        exact hsmall (((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primesLE hq)
          (Nat.prime_of_mem_primesLE hX)).mp dv) ▸ Nat.le_of_mem_primesLE hq)
      · simpa [sq] using Nat.squarefree_iff_prime_squarefree.mp hg q (Nat.prime_of_mem_primesLE hq)
  have low' := (card_le_card low).trans (card_union_le ..)
  have high' := (card_le_card high).trans (card_union_le ..)
  dsimp only
  rw [show primeCount (passesFiniteSieve first L.primesLE k) X = pass.card from primeCount_card ..,
    show primeCount (fun p => Squarefree (prefixProduct first p k)) X = good.card from primeCount_card ..]
  exact ⟨low'.trans (Nat.add_le_add_left (card_biUnion_le ..) _),by simpa using high'⟩

/-- The proportion of prime seeds up to X with squarefree k-term prefix product
tends to the explicit Euler product for either Cunningham recurrence. -/
theorem prefix_proportion (hAP : FixedProgressionCounts)
    (scale : Tendsto (fun N : ℕ => (N.primeCounting:ℝ)*Real.log N/N) atTop (𝓝 1))
    (first : Bool) (k : ℕ) :
    HasProportion (fun p => Squarefree (prefixProduct first p k)) (prefixDensity k) := by
  let G := fun p => Squarefree (prefixProduct first p k)
  let P := fun L : ℕ => ∏ q ∈ L.primesLE, localFactor first q k
  have finiteLim (L : ℕ) : HasProportion (passesFiniteSieve first L.primesLE k) (P L) :=
    finite_prefix_proportion hAP first L.primesLE (fun _ h => Nat.prime_of_mem_primesLE h) k
  have euler := tendsto_prefix_product first k
  have πinf := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
  apply tendsto_order.mpr
  constructor
  · intro c hc
    let e := (prefixDensity k-c)/3
    have he : 0<e := by dsimp [e]; linarith
    have near : ∀ᶠ L : ℕ in atTop, c+e<P L := euler.eventually_const_lt (by dsimp [e]; linarith)
    obtain ⟨N,hN⟩ := exists_nat_gt ((k:ℝ)*6528/e)
    obtain ⟨L,hl,hlarge,hN'⟩ :=
      (near.and ((eventually_ge_atTop (2^k+2)).and (eventually_ge_atTop N))).exists
    have hL : 0<L := by have := pow_pos (by decide : 0<(2:ℕ)) k; omega
    have err : (k:ℝ)*(6528/L) < e := by
      have hl' := hN.trans_le (show (N:ℝ)≤L by exact_mod_cast hN')
      rw [div_lt_iff₀ he] at hl'
      rw [←mul_div_assoc,div_lt_iff₀ (by exact_mod_cast hL : (0:ℝ)<L)]
      linarith only [hl']
    have site (i : Fin k) : ∀ᶠ X : ℕ in atTop,
        ((tailClass first k L X i).card:ℝ)/X.primeCounting ≤ 6528/L :=
      large_square_proportion scale _ _ _ hL
    filter_upwards [(finiteLim L).eventually_const_lt hl,eventually_all.mpr site] with X hX hsite
    have cnt := (cutoff_counts first hlarge X).1
    have cast : (primeCount (passesFiniteSieve first L.primesLE k) X:ℝ) ≤
        primeCount G X + ∑ i : Fin k, ((tailClass first k L X i).card : ℝ) := by exact_mod_cast cnt
    have hdiv := div_le_div_of_nonneg_right cast (Nat.cast_nonneg (α:=ℝ) X.primeCounting)
    rw [add_div, sum_div] at hdiv
    have hsum := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin k))) => hsite i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    change c+e < (primeCount (passesFiniteSieve first L.primesLE k) X : ℝ)/X.primeCounting at hX
    change c < (primeCount G X : ℝ)/X.primeCounting
    linarith only [hdiv,hsum,hX,err]
  · intro c hc
    obtain ⟨L,hL,hlarge⟩ := ((euler.eventually_lt_const hc).and (eventually_ge_atTop (2^k+2))).exists
    have lim := (finiteLim L).add (πinf.const_div_atTop ((L+1:ℕ):ℝ))
    have eventual := lim.eventually_lt_const (show P L+0<c by simpa using hL)
    filter_upwards [eventual] with X hX
    have cnt := (cutoff_counts first hlarge X).2
    have cast : (primeCount G X:ℝ) ≤ primeCount (passesFiniteSieve first L.primesLE k) X + ((L+1:ℕ):ℝ) := by
      exact_mod_cast cnt
    have bound := div_le_div_of_nonneg_right cast (Nat.cast_nonneg (α:=ℝ) X.primeCounting)
    rw [add_div] at bound
    exact bound.trans_lt hX

/-- Fraction of all primes up to X surviving through the first k terms. -/
noncomputable def survivalShare (first : Bool) (X k : ℕ) : ℝ :=
  (primeCount (fun p => Squarefree (prefixProduct first p k)) X : ℝ) / X.primeCounting

/-- Fraction of all primes up to X for which site k first gives a square in the running product. -/
noncomputable def firstSquareShare (first : Bool) (X k : ℕ) : ℝ :=
  (primeCount (fun p => Squarefree (prefixProduct first p k) ∧
    ¬ Squarefree (prefixProduct first p (k+1))) X : ℝ) / X.primeCounting

private theorem step_eq (first : Bool) (k X : ℕ) :
    survivalShare first X k - survivalShare first X (k+1) = firstSquareShare first X k := by
  classical
  let S (j X : ℕ) := X.primesLE.filter (fun p => Squarefree (prefixProduct first p j))
  have sub (X : ℕ) : S (k+1) X ⊆ S k X := by
    intro p h
    obtain ⟨hp,h'⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨hp,Squarefree.squarefree_of_dvd ?_ h'⟩
    change (∏ i ∈ range k, term first p i) ∣ ∏ i ∈ range (k+1), term first p i
    rw [prod_range_succ]
    exact dvd_mul_right ..
  unfold survivalShare firstSquareShare
  rw [show primeCount (fun p => Squarefree (prefixProduct first p k)) X = (S k X).card from primeCount_card ..,
    show primeCount (fun p => Squarefree (prefixProduct first p (k+1))) X = (S (k+1) X).card from primeCount_card ..]
  have eq : S k X \ S (k+1) X = X.primesLE.filter (fun p => Squarefree (prefixProduct first p k) ∧
        ¬ Squarefree (prefixProduct first p (k+1))) := by
    ext p
    simp [S]
    tauto
  rw [←sub_div,←Nat.cast_sub (card_le_card (sub X)),←card_sdiff_of_subset (sub X),eq]
  rw [primeCount_card]

/-- Ordinary proportion of the first failed squarefree prefix at site k. -/
theorem first_square_proportion (hAP : FixedProgressionCounts)
    (scale : Tendsto (fun N : ℕ => (N.primeCounting:ℝ)*Real.log N/N) atTop (𝓝 1))
    (first : Bool) (k : ℕ) :
    HasProportion (fun p => Squarefree (prefixProduct first p k) ∧
      ¬ Squarefree (prefixProduct first p (k+1))) (prefixDensity k - prefixDensity (k+1)) := by
  exact ((prefix_proportion hAP scale first k).sub (prefix_proportion hAP scale first (k+1))).congr
    (fun X => step_eq first k X)

/-- Convergence is uniform in the prefix length, including lengths chosen as functions of X. -/
theorem uniform_prefix_proportions (hAP : FixedProgressionCounts)
    (scale : Tendsto (fun N : ℕ => (N.primeCounting:ℝ)*Real.log N/N) atTop (𝓝 1))
    (first : Bool) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ,
      |(primeCount (fun p => Squarefree (prefixProduct first p k)) X : ℝ) / X.primeCounting -
        prefixDensity k| < ε := by
  classical
  let s (X k : ℕ) := (primeCount (fun p => Squarefree (prefixProduct first p k)) X : ℝ) /
    X.primeCounting
  have decreasing (X : ℕ) : Antitone (s X) := by
    apply antitone_nat_of_succ_le
    intro k
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply primeCount_mono
    intro p hs
    apply Squarefree.squarefree_of_dvd _ hs
    change (∏ i ∈ range k, term first p i) ∣ ∏ i ∈ range (k+1), term first p i
    rw [prod_range_succ]
    exact dvd_mul_right ..
  have decD : Antitone prefixDensity := antitone_nat_of_succ_le density_succ_le
  obtain ⟨K,hK⟩ := (prefixDensity_tendsto_zero.eventually_lt_const (half_pos he)).exists
  have onSmall (k : Fin (K+1)) : ∀ᶠ X : ℕ in atTop, |s X k - prefixDensity k| < ε :=
    (Metric.tendsto_nhds.mp (prefix_proportion hAP scale first k) ε he).mono
      (fun _ h => by simpa only [Real.dist_eq] using h)
  have atK : ∀ᶠ X : ℕ in atTop, s X K < ε :=
    (prefix_proportion hAP scale first K).eventually_lt_const (by linarith)
  filter_upwards [eventually_all.mpr onSmall,atK] with X small hX
  intro k
  by_cases hk : k≤K
  · exact small ⟨k,by omega⟩
  · have ds := decreasing X (by omega : K≤k)
    have dd := decD (by omega : K≤k)
    have ns : 0 ≤ s X k := by dsimp [s]; positivity
    have nd := prefixDensity_pos k
    change |s X k - prefixDensity k| < ε
    rw [abs_lt]
    constructor <;> linarith

/-- The entire first-square law converges in ℓ¹ over the positive sites. -/
theorem first_square_total_variation (hAP : FixedProgressionCounts)
    (scale : Tendsto (fun N : ℕ => (N.primeCounting:ℝ)*Real.log N/N) atTop (𝓝 1))
    (first : Bool) :
    Tendsto (fun X : ℕ => ∑' j : ℕ,
      |firstSquareShare first X (j+1) - (prefixDensity (j+1) - prefixDensity (j+2))|)
      atTop (𝓝 0) := by
  let a (X j : ℕ) := firstSquareShare first X (j+1)
  let b (j : ℕ) := prefixDensity (j+1) - prefixDensity (j+2)
  have ha (X j : ℕ) : 0 ≤ a X j := by unfold a firstSquareShare; positivity
  have hb (j : ℕ) : 0 ≤ b j := sub_nonneg.mpr (density_succ_le _)
  have prob : HasSum b 1 := first_square_total
  have bound (X n : ℕ) : ∑ j ∈ range n, a X j ≤ 1 := by
    have telescope : ∑ j ∈ range n, a X j =
        survivalShare first X 1 - survivalShare first X (n+1) := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih, show a X n = _ from (step_eq first (n+1) X).symm]; ring
    rw [telescope]
    have nonneg : 0 ≤ survivalShare first X (n+1) := by unfold survivalShare; positivity
    have le : primeCount (fun p => Squarefree (prefixProduct first p 1)) X ≤ X.primeCounting := by
      classical
      rw [primeCount_card,← Nat.primesLE_card_eq_primeCounting]
      exact card_le_card (filter_subset ..)
    have atOne : survivalShare first X 1 ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast le) (Nat.cast_nonneg _)
    linarith
  have hs (X) : Summable (a X) := summable_of_sum_range_le (ha X) (bound X)
  let M (X j : ℕ) := min (a X j) (b j)
  have hm (X) : Summable (M X) := Summable.of_nonneg_of_le
    (fun j => le_min (ha X j) (hb j)) (fun j => min_le_right ..) prob.summable
  have hlim : Tendsto (fun X => ∑' j, M X j) atTop (𝓝 1) := by
    rw [←prob.tsum_eq]
    apply tendsto_tsum_of_dominated_convergence prob.summable
    · intro j
      have h : Tendsto (fun X => a X j) atTop (𝓝 (b j)) := first_square_proportion hAP scale first (j+1)
      simpa [M] using h.min (tendsto_const_nhds (x:=b j))
    · exact Eventually.of_forall fun X j => by
        dsimp [M]
        rw [abs_of_nonneg (le_min (ha _ _) (hb _))]
        exact min_le_right ..
  have upper (X : ℕ) : (∑' j, |a X j - b j|) ≤ 2 - 2 * ∑' j, M X j := by
    have expr (j : ℕ) : |a X j - b j| = (a X j+b j) - 2*M X j := by
      dsimp [M]
      rcases le_total (a X j) (b j) with h|h
      · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
    simp_rw [expr]
    rw [((hs X).add prob.summable).tsum_sub ((hm X).mul_left _),
      (hs X).tsum_add prob.summable,tsum_mul_left,prob.tsum_eq]
    linarith only [Real.tsum_le_of_sum_range_le (ha X) (bound X)]
  apply squeeze_zero (fun X => tsum_nonneg fun j => abs_nonneg _) upper
  simpa using (tendsto_const_nhds (x:=(2:ℝ))).sub (hlim.const_mul 2)

#print axioms finite_class_proportion
#print axioms large_square_proportion
#print axioms finite_prefix_proportion
#print axioms prefix_proportion
#print axioms first_square_proportion
#print axioms uniform_prefix_proportions
#print axioms first_square_total_variation

end CunninghamChain.NaturalCounts
