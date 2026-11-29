import CunninghamPairedRoughStops

/-! Prescribed prime divisors exclusive to opposite ends of finite Cunningham prefixes. -/
namespace CunninghamChain.PairedRough
open Finset Filter PrimeSeedSieve

private def lengthOf (k l : ℕ) (b : Bool) : ℕ := if b then k else l

/-- The terminal term in the residue field for the chosen sign and length. -/
def terminalResidue (h k l q : ℕ) (b : Bool) (x : ZMod q) : ZMod q :=
  residue q (2^lengthOf k l b) (base h b (lengthOf k l b)) x

/-- Cross-products that test one assigned terminal against every protected prefix
form and the opposite terminal. Values are normalized at seed two. -/
def terminalCongruences (h k l q : ℕ) (b : Bool) : Prop :=
  let t := lengthOf k l b
  let u := lengthOf k l (!b)
  q≠2 ∧ (∀ z, ¬ slopes k l z * base h b t ≡ 2^t * constants h k l z [MOD q]) ∧
    ¬ 2^u * base h b t ≡ 2^t * base h (!b) u [MOD q]

private theorem common_root_iff {q : ℕ} [Fact q.Prime] (a c A C : ℕ) (x : ZMod q)
    (unit : (A:ZMod q)≠0) (hit : residue q A C x=0) :
    residue q a c x=0 ↔ a*C ≡ A*c [MOD q] := by
  rw [←ZMod.natCast_eq_natCast_iff]
  push_cast
  unfold residue at *
  constructor
  · intro bad
    linear_combination (a:ZMod q)*hit-(A:ZMod q)*bad
  · intro eq
    apply (mul_eq_zero.mp ?_).resolve_left unit
    linear_combination (a:ZMod q)*hit-eq

/-- A prescribed prime can be used on one side exactly when it passes every
cross-product test. At 2 the two positive-index terminals are always odd. -/
theorem terminal_root_iff {h k l q : ℕ} (hk : 0<k) (hl : 0<l) (hp : q.Prime) (b : Bool) :
    (∃ x : ZMod q, avoids h k l q x ∧ terminalResidue h k l q b x=0 ∧
      terminalResidue h k l q (!b) x≠0) ↔ terminalCongruences h k l q b := by
  let : Fact q.Prime := ⟨hp⟩
  by_cases two : q=2
  · subst q
    refine ⟨?_,fun a => (a.1 rfl).elim⟩
    rintro ⟨x,_,hit,_⟩
    cases b <;> simp [terminalResidue,lengthOf,residue_site,show (2:ZMod 2)=0 from ZMod.natCast_self 2,
      zero_pow hk.ne',zero_pow hl.ne'] at hit
  let t := lengthOf k l b
  let u := lengthOf k l (!b)
  have nz : (2:ZMod q)≠0 := (ZMod.natCast_eq_zero_iff 2 q).not.mpr
    ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).not.mpr two)
  have unit : ((2^t:ℕ):ZMod q)≠0 := by push_cast; exact pow_ne_zero _ nz
  have collisions (x : ZMod q) (hit : terminalResidue h k l q b x=0) (a c : ℕ) :=
    common_root_iff a c (2^t) (base h b t) x unit hit
  constructor
  · rintro ⟨x,ok,hit,away⟩
    exact ⟨two,fun z => (collisions x hit _ _).not.mp ((avoids_iff ..).mp ok z),
      (collisions x hit (2^u) (base h (!b) u)).not.mp away⟩
  · rintro ⟨_,prefixOK,other⟩
    let x : ZMod q := 2-(base h b t:ZMod q)/((2^t:ℕ):ZMod q)
    have hit : terminalResidue h k l q b x=0 := by
      change ((2^t:ℕ):ZMod q)*(x-2)+(base h b t:ZMod q)=0
      dsimp only [x]
      field_simp
      ring
    exact ⟨x,(avoids_iff ..).mpr (fun z => (collisions x hit _ _).not.mpr (prefixOK z)),hit,
      (collisions x hit (2^u) (base h (!b) u)).not.mpr other⟩

#print axioms terminal_root_iff

private theorem eventually_incongruent {x y : ℕ} (ne : x≠y) :
    ∀ᶠ q : ℕ in atTop, ¬x≡y [MOD q] := by
  filter_upwards [eventually_gt_atTop (x+y)] with q big h
  exact ne (h.eq_of_lt_of_lt (by omega) (by omega))

private theorem split_residues {h k l : ℕ} (hk : 0<k) (hl : 0<l) (gap : h≠1) (b : Bool) :
    ∀ᶠ q : ℕ in atTop, q.Prime → ∃ x : ZMod q, avoids h k l q x ∧
      terminalResidue h k l q b x=0 ∧ terminalResidue h k l q (!b) x≠0 := by
  let t := lengthOf k l b
  let u := lengthOf k l (!b)
  have ht : 0<t := by cases b <;> simp_all [t,lengthOf]
  have sep : ∀ z, slopes k l z * base h b t ≠ 2^t * constants h k l z := by
    apply (sites_iff (k:=k) (l:=l) (fun e i => 2^i*base h b t ≠ 2^t*base h e i)).mpr
    exact ⟨fun i hi => terminal_distinct gap b true ht (fun e => by simpa [t,lengthOf,e] using hi),
      fun i hi => terminal_distinct gap b false ht (fun e => by simpa [t,lengthOf,e] using hi)⟩
  have other := terminal_distinct (h:=h) (i:=t) (j:=u) gap b (!b) ht (by cases b <;> simp)
  have all : ∀ᶠ q : ℕ in atTop, ∀ z, ¬ slopes k l z * base h b t ≡ 2^t * constants h k l z [MOD q] :=
    eventually_all.mpr (fun z => eventually_incongruent (sep z))
  filter_upwards [all,eventually_incongruent other,eventually_gt_atTop 2] with q safe apart large hp
  exact (terminal_root_iff hk hl hp b).mpr ⟨large.ne',safe,apart⟩

/-- Both prefixes have bounded factor counts and exclude the small primes. Each
specified prime divides exactly its assigned terminal value. -/
def prescribedStops (h k l B : ℕ) (U V : Finset ℕ) (n : ℕ) : Prop :=
  (∀ i < k, rough (1152*(k+l)+117) B (firstKindTerm n i)) ∧
  (∀ i < l, rough (1152*(k+l)+117) B (secondKindTerm (n+h) i)) ∧
  ¬(firstKindTerm n k).Prime ∧ ¬(secondKindTerm (n+h) l).Prime ∧
  (∀ q ∈ U, q ∣ firstKindTerm n k ∧ ¬q ∣ secondKindTerm (n+h) l) ∧
  (∀ q ∈ V, q ∣ secondKindTerm (n+h) l ∧ ¬q ∣ firstKindTerm n k)

/-- The cutoffs and the assigned terminal primes may be chosen independently
after the common lower threshold for assigned primes has been fixed. -/
def prescribedSupply (h k l : ℕ) : Prop :=
  ∃ D : ℕ, ∀ U V : Finset ℕ, Disjoint U V →
    (∀ q ∈ U ∪ V, D<q ∧ q.Prime) → ∀ B : ℕ,
      {n : ℕ | n.Prime ∧ prescribedStops h k l B U V n}.Infinite


/-- Check the original finite prefix test and one finite residue problem per assigned prime. -/
def assignedLocalTest (h k l : ℕ) (U V : Finset ℕ) : Prop :=
  localTest h k l ∧ ∀ q ∈ U ∪ V, ∃ x : ZMod q, avoids h k l q x ∧
    (q∈U → terminalResidue h k l q true x=0 ∧ terminalResidue h k l q false x≠0) ∧
    (q∈V → terminalResidue h k l q false x=0 ∧ terminalResidue h k l q true x≠0)

/-- The local test requires only integer products modulo each assigned prime. -/
theorem assignedLocalTest_iff_congruences {h k l : ℕ} (hk : 0<k) (hl : 0<l)
    {U V : Finset ℕ} (primes : ∀ q∈U∪V, q.Prime) :
    assignedLocalTest h k l U V ↔ localTest h k l ∧ Disjoint U V ∧
      (∀ q∈U, terminalCongruences h k l q true) ∧ (∀ q∈V, terminalCongruences h k l q false) := by
  constructor
  · rintro ⟨prefixOK,marked⟩
    have left (q : ℕ) (hu : q∈U) := marked q (mem_union_left V hu)
    have right (q : ℕ) (hv : q∈V) := marked q (mem_union_right U hv)
    refine ⟨prefixOK,Finset.disjoint_left.mpr ?_,?_,?_⟩
    · intro q hu hv
      obtain ⟨_,_,u,v⟩ := left q hu
      exact (u hu).2 (v hv).1
    · intro q hu
      obtain ⟨x,ok,u,_⟩ := left q hu
      exact (terminal_root_iff hk hl (primes q (mem_union_left V hu)) true).mp ⟨x,ok,u hu⟩
    · intro q hv
      obtain ⟨x,ok,_,v⟩ := right q hv
      exact (terminal_root_iff hk hl (primes q (mem_union_right U hv)) false).mp ⟨x,ok,v hv⟩
  · rintro ⟨prefixOK,disj,u,v⟩
    refine ⟨prefixOK,fun q hq => ?_⟩
    have prime := primes q hq
    rcases mem_union.mp hq with hu|hv
    · obtain ⟨x,ok,hit,miss⟩ := (terminal_root_iff hk hl prime true).mpr (u q hu)
      exact ⟨x,ok,fun _ => ⟨hit,miss⟩,fun hv => (Finset.disjoint_left.mp disj hu hv).elim⟩
    · obtain ⟨x,ok,hit,miss⟩ := (terminal_root_iff hk hl prime false).mpr (v q hv)
      exact ⟨x,ok,fun hu => (Finset.disjoint_left.mp disj hu hv).elim,fun _ => ⟨hit,miss⟩⟩

#print axioms assignedLocalTest_iff_congruences

private lemma terminal_dvd_iff (h k l q n : ℕ) (hn : 2≤n) (b : Bool) :
    q ∣ (if b then firstKindTerm n k else secondKindTerm (n+h) l) ↔
      terminalResidue h k l q b n=0 := by
  rw [←ZMod.natCast_eq_zero_iff]
  cases b
  · change ((secondKindTerm (n+h) l:ℕ):ZMod q)=0 ↔ _
    rw [←show term (2^l) (base h false l) n = secondKindTerm (n+h) l from term_chain hn h false l,
      term_cast _ _ _ _ hn]
    rfl
  · change ((firstKindTerm n k:ℕ):ZMod q)=0 ↔ _
    rw [←show term (2^k) (base h true k) n = firstKindTerm n k from term_chain hn h true k,
      term_cast _ _ _ _ hn]
    rfl

private theorem local_of_prescribed {h k l : ℕ} {U V : Finset ℕ}
    (primes : ∀ q∈U∪V, q.Prime)
    (s : ∀ B, {n : ℕ | n.Prime ∧ prescribedStops h k l B U V n}.Infinite) :
    assignedLocalTest h k l U V := by
  have witness (q : ℕ) (hp : q.Prime) : ∃ x : ZMod q, avoids h k l q x ∧
      (q∈U → terminalResidue h k l q true x=0 ∧ terminalResidue h k l q false x≠0) ∧
      (q∈V → terminalResidue h k l q false x=0 ∧ terminalResidue h k l q true x≠0) := by
    obtain ⟨n,prime,plus,minus,_,_,left,right⟩ := (s q).nonempty
    have hn := prime.two_le
    have clear (b : Bool) (i : ℕ)
        (free : rough (1152*(k+l)+117) q (if b then firstKindTerm n i else secondKindTerm (n+h) i)) :
        residue q (2^i) (base h b i) n≠0 := by
      rw [←term_cast _ _ _ _ hn]
      intro zero
      have div := (ZMod.natCast_eq_zero_iff ..).mp zero
      rw [term_chain hn] at div
      exact (lt_irrefl q) (free.2 q hp div)
    have safe := (sites_iff (k:=k) (l:=l) (fun b i => residue q (2^i) (base h b i) n≠0)).mpr
      ⟨fun i hi => clear true i (plus i hi),fun i hi => clear false i (minus i hi)⟩
    have plus_dvd := terminal_dvd_iff h k l q n hn true
    have minus_dvd := terminal_dvd_iff h k l q n hn false
    exact ⟨n,(avoids_iff ..).mpr safe,
      fun u => ⟨plus_dvd.mp (left q u).1,minus_dvd.not.mp (left q u).2⟩,
      fun v => ⟨minus_dvd.mp (right q v).1,plus_dvd.not.mp (right q v).2⟩⟩
  exact ⟨fun q hq => (witness q (Nat.prime_of_mem_primesLE hq)).imp fun _ hx => hx.1,
    fun q hq => witness q (primes q hq)⟩

private theorem realize_nonempty (bv : BombieriVinogradov) {h k l : ℕ}
    (hk : 0<k) (hl : 0<l) {U V : Finset ℕ} (nu : U.Nonempty) (nv : V.Nonempty)
    (primes : ∀ q∈U∪V, q.Prime) (valid : assignedLocalTest h k l U V) :
    ∀ B, {n : ℕ | n.Prime ∧ prescribedStops h k l B U V n}.Infinite := by
  classical
  obtain ⟨localOK,marked⟩ := valid
  intro B
  apply Set.infinite_of_forall_exists_gt
  intro N
  have chooseAt (q : ℕ) : ∃ x : ZMod q, (q.Prime → avoids h k l q x) ∧
      (q∈U → terminalResidue h k l q true x=0 ∧ terminalResidue h k l q false x≠0) ∧
      (q∈V → terminalResidue h k l q false x=0 ∧ terminalResidue h k l q true x≠0) := by
    by_cases m : q∈U∪V
    · obtain ⟨x,hx,u,v⟩ := marked q m
      exact ⟨x,fun _ => hx,u,v⟩
    have u : q∉U := fun hu => m (mem_union_left V hu)
    have v : q∉V := fun hv => m (mem_union_right U hv)
    by_cases hp : q.Prime
    · obtain ⟨x,hx⟩ := (localTest_iff_all hk hl).mp localOK q hp
      exact ⟨x,fun _ => hx,fun hu => (u hu).elim,fun hv => (v hv).elim⟩
    · exact ⟨0,fun hq => (hp hq).elim,fun hu => (u hu).elim,fun hv => (v hv).elim⟩
  choose x safe assignU assignV using chooseAt
  let cut := B + (U∪V).sup id
  have below (q : ℕ) (hq : q∈U∪V) : q≤cut := (le_sup (f:=id) hq).trans (Nat.le_add_left ..)
  have seeds := prime_realization bv (slopes k l) (constants h k l)
    (fun _ => pow_pos (by decide) _) (fun z => base_pos h _ _) x
    (fun q hp => ⟨avoids_unit hp hk (safe q hp),(avoids_iff ..).mp (safe q hp)⟩) cut
  obtain ⟨n,⟨prime,cls,good⟩,big⟩ := Set.infinite_iff_exists_gt.mp seeds (N+cut+2)
  have hn := prime.two_le
  have each (b : Bool) (i : ℕ)
      (hz : rough (1152*(k+l)+117) cut (term (2^i) (base h b i) n)) :
      rough (1152*(k+l)+117) B (if b then firstKindTerm n i else secondKindTerm (n+h) i) := by
    rw [term_chain hn] at hz
    exact ⟨hz.1,fun q hp div => (Nat.le_add_right ..).trans_lt (hz.2 q hp div)⟩
  obtain ⟨plus,minus⟩ := (sites_iff (k:=k) (l:=l)
    (fun b i => rough (1152*(k+l)+117) cut (term (2^i) (base h b i) n))).mp good
  have mod_iff (b : Bool) (q : ℕ) (hq : q∈U∪V) :
      q ∣ (if b then firstKindTerm n k else secondKindTerm (n+h) l) ↔
        terminalResidue h k l q b (x q)=0 := by
    rw [terminal_dvd_iff h k l q n hn b,cls q (Nat.mem_primesLE.mpr ⟨below q hq,primes q hq⟩)]
  have plusHits (q : ℕ) (hq : q∈U) := And.intro
    ((mod_iff true q (mem_union_left V hq)).mpr (assignU q hq).1)
    ((mod_iff false q (mem_union_left V hq)).not.mpr (assignU q hq).2)
  have minusHits (q : ℕ) (hq : q∈V) := And.intro
    ((mod_iff false q (mem_union_right U hq)).mpr (assignV q hq).1)
    ((mod_iff true q (mem_union_right U hq)).not.mpr (assignV q hq).2)
  have composite (b : Bool) (q : ℕ) (hq : q∈U∪V)
      (div : q ∣ (if b then firstKindTerm n k else secondKindTerm (n+h) l)) :
      ¬(if b then firstKindTerm n k else secondKindTerm (n+h) l).Prime := by
    have e : (if b then firstKindTerm n k else secondKindTerm (n+h) l) =
      term (2^lengthOf k l b) (base h b (lengthOf k l b)) n := by
      cases b
      · exact (term_chain hn h false l).symm
      · exact (term_chain hn h true k).symm
    intro pr
    have eq := (Nat.prime_dvd_prime_iff_eq (primes q hq) pr).mp div
    have bound := Nat.le_mul_of_pos_left (n-2) (pow_pos (by decide : 0<2) (lengthOf k l b))
    have small := below q hq
    rw [e] at eq
    unfold term at eq
    omega
  obtain ⟨u,hu⟩ := nu
  obtain ⟨v,hv⟩ := nv
  exact ⟨n,⟨prime,(fun i hi => each true i (plus i hi)),(fun i hi => each false i (minus i hi)),
    composite true u (mem_union_left V hu) (plusHits u hu).1,
    composite false v (mem_union_right U hv) (minusHits v hv).1,plusHits,minusHits⟩,by omega⟩

private theorem admissible_gap_ne_one {h k l : ℕ} (hk : 0<k) (hl : 0<l)
    (localOK : localTest h k l) : h≠1 := by
  rintro rfl
  obtain ⟨x,hx⟩ := (localTest_iff_all hk hl).mp localOK 2 Nat.prime_two
  have a := hx.1 0 hk
  have b := hx.2 0 hl
  fin_cases x <;> revert a b <;> decide

/-- The finite test characterizes any two sets of assigned primes. Either set can
be empty because two fresh primes can always be used to force the composite stops. -/
theorem assigned_terminal_primes_iff_of_bv (bv : BombieriVinogradov) {h k l : ℕ}
    (hk : 0<k) (hl : 0<l) {U V : Finset ℕ} (primes : ∀ q∈U∪V, q.Prime) :
    (∀ B, {n : ℕ | n.Prime ∧ prescribedStops h k l B U V n}.Infinite) ↔
      assignedLocalTest h k l U V := by
  classical
  refine ⟨local_of_prescribed primes,?_⟩
  intro valid B
  obtain ⟨ok,apart,left,right⟩ := (assignedLocalTest_iff_congruences hk hl primes).mp valid
  have gap := admissible_gap_ne_one hk hl ok
  obtain ⟨D,split⟩ := eventually_atTop.mp (eventually_all.mpr (split_residues hk hl gap))
  obtain ⟨P,hP,pP⟩ := Nat.exists_infinite_primes ((U∪V).sup id+D+1)
  obtain ⟨Q,hQ,pQ⟩ := Nat.exists_infinite_primes (P+1)
  have bound {q : ℕ} (hq : q∈U∪V) : q<P :=
    lt_of_le_of_lt (le_sup (f:=id) hq) (by omega)
  have freshP : P∉V := fun h => (bound (mem_union_right U h)).false
  have freshQ : Q∉U := fun h => by have := bound (mem_union_left V h); omega
  have diff : P≠Q := by omega
  have distinct : Disjoint (insert P U) (insert Q V) := by
    simpa [disjoint_insert_left,disjoint_insert_right,diff.symm,freshP,freshQ] using apart
  have extPrime : ∀ q∈insert P U ∪ insert Q V, q.Prime := by
    intro q hq
    simp only [mem_union,mem_insert] at hq
    rcases hq with (rfl|hu)|(rfl|hv)
    · exact pP
    · exact primes q (mem_union_left V hu)
    · exact pQ
    · exact primes q (mem_union_right U hv)
  have extra := (assignedLocalTest_iff_congruences hk hl extPrime).mpr
    ⟨ok,distinct,fun q hq => (mem_insert.mp hq).elim (fun eq => eq ▸
      (terminal_root_iff hk hl pP true).mp (split P (by omega) true pP)) (left q),
      fun q hq => (mem_insert.mp hq).elim (fun eq => eq ▸
      (terminal_root_iff hk hl pQ false).mp (split Q (by omega) false pQ)) (right q)⟩
  have supply := realize_nonempty bv hk hl (insert_nonempty P U) (insert_nonempty Q V)
    extPrime extra B
  apply supply.mono
  rintro n ⟨hn,first,second,stopFirst,stopSecond,hitFirst,hitSecond⟩
  exact ⟨hn,first,second,stopFirst,stopSecond,fun q hq => hitFirst q (mem_insert_of_mem hq),
    fun q hq => hitSecond q (mem_insert_of_mem hq)⟩

#print axioms assigned_terminal_primes_iff_of_bv

private theorem prescribed_of_local {h k l : ℕ} (bv : BombieriVinogradov)
    (hk : 0<k) (hl : 0<l) (localOK : localTest h k l) : prescribedSupply h k l := by
  classical
  have gap := admissible_gap_ne_one hk hl localOK
  obtain ⟨D,split⟩ := eventually_atTop.mp (eventually_all.mpr (split_residues hk hl gap))
  refine ⟨D,fun U V separate high => (assigned_terminal_primes_iff_of_bv bv hk hl
    (fun q hq => (high q hq).2)).mpr ⟨localOK,?_⟩⟩
  intro q hq
  obtain ⟨large,prime⟩ := high q hq
  rcases mem_union.mp hq with pu|pv
  · obtain ⟨x,hx,hit,miss⟩ := split q large.le true prime
    exact ⟨x,hx,fun _ => ⟨hit,miss⟩,fun hv => (Finset.disjoint_left.mp separate pu hv).elim⟩
  · obtain ⟨x,hx,hit,miss⟩ := split q large.le false prime
    exact ⟨x,hx,fun hu => (Finset.disjoint_left.mp separate hu pv).elim,fun _ => ⟨hit,miss⟩⟩

/-- The finite local test characterizes prime-seed supply with any two
disjoint sets of sufficiently large terminal prime divisors. -/
theorem prescribed_terminal_primes_iff_of_bv (bv : BombieriVinogradov) {h k l : ℕ}
    (hk : 0<k) (hl : 0<l) : prescribedSupply h k l ↔ localTest h k l := by
  refine ⟨?_,prescribed_of_local bv hk hl⟩
  rintro ⟨D,all⟩
  obtain ⟨Q,hQ,pQ⟩ := Nat.exists_infinite_primes (D+1)
  obtain ⟨R,hR,pR⟩ := Nat.exists_infinite_primes (Q+1)
  have lt : Q<R := by omega
  have high (q : ℕ) (hq : q∈({Q}:Finset ℕ)∪{R}) : D<q ∧ q.Prime := by
    simp only [mem_union,mem_singleton] at hq
    rcases hq with rfl|rfl
    · exact ⟨by omega,pQ⟩
    · exact ⟨by omega,pR⟩
  apply (paired_prime_rough_stops_iff bv hk hl).mp
  refine ⟨Q,R,pQ,pR,lt,fun B => ?_⟩
  have s := all {Q} {R} (by simpa using lt.ne) high B
  refine s.mono ?_
  rintro n ⟨hn,prefixP,prefixM,stopP,stopM,hitsP,hitsM⟩
  exact ⟨hn.two_le,hn,prefixP,prefixM,(hitsP Q (mem_singleton_self _)).1,stopP,
    (hitsM R (mem_singleton_self _)).1,stopM⟩

#print axioms prescribed_terminal_primes_iff_of_bv
end CunninghamChain.PairedRough
