import CunninghamSquarefreePrimeSeeds

/-! The first individual nonsquarefree term on a pair of opposite Cunningham orbits. -/
namespace CunninghamChain.JointSquareSites

open SquarefreeSeeds

def FirstSquareSite (first : Bool) (p r : ℕ) : Prop :=
  0 < r ∧ (∀ j < r, Squarefree (term first p j)) ∧ ¬ Squarefree (term first p r)

private lemma nine_table : ∀ a : ZMod 9, a ≠ 0 →
    ∃ b : Bool, ∃ i : Fin 5, value b (i.val+1) a = 0 := by decide +kernel

/-- One of the first five positive sites in the two orbits is divisible by nine. -/
theorem early_nine {p : ℕ} (hp : p.Prime) :
    ∃ b : Bool, ∃ j : ℕ, 0<j ∧ j≤5 ∧ 9 ∣ term b p j := by
  have nz : (p:ZMod 9)≠0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff ..).mp hz
    rcases (Nat.dvd_prime hp).mp hd with e|e
    · omega
    · subst p; exact (by decide : ¬Nat.Prime 9) hp
  obtain ⟨b,i,eq⟩ := nine_table p nz
  refine ⟨b,i.val+1,by omega,by omega,(ZMod.natCast_eq_zero_iff ..).mp ?_⟩
  rw [cast_term b hp.pos]; exact eq

theorem min_first_square_site_le_five {p r s : ℕ} (hp : p.Prime)
    (hr : FirstSquareSite true p r) (hs : FirstSquareSite false p s) : min r s ≤ 5 := by
  obtain ⟨b,j,_,bound,hd⟩ := early_nine hp
  by_contra! h
  have sq : Squarefree (term b p j) := by
    cases b with
    | false => exact hs.2.1 j (by omega)
    | true => exact hr.2.1 j (by omega)
  exact Nat.squarefree_iff_prime_squarefree.mp sq 3 (by decide) (by simpa only [pow_two] using hd)


private def bias (b : Bool) (i : ℕ) : ℤ := if b then 2^i-1 else 1-2^i

private def det (b : Bool) (i : ℕ) (d : Bool) (j : ℕ) : ℤ :=
  2^j*bias b i - 2^i*bias d j

private lemma det_ne {b d : Bool} {i j : ℕ} (hi : 0 < i) (different : b≠d ∨ i≠j) :
    det b i d j ≠ 0 := by
  have eqexp (h : (2:ℤ)^i=(2:ℤ)^j) : i=j :=
    pow_right_injective₀ (by decide : (0:ℤ)<2) (by decide : (2:ℤ)≠1) h
  have A : 1 < (2:ℤ)^i := one_lt_pow₀ (by decide) hi.ne'
  have B : 1 ≤ (2:ℤ)^j := one_le_pow₀ (by decide)
  have pos : 0 < 2*(2:ℤ)^i*2^j-2^i-2^j := by
    nlinarith only [A,B,mul_pos (sub_pos.mpr A) (lt_of_lt_of_le zero_lt_one B),
      mul_nonneg (sub_nonneg.mpr B) (le_trans zero_le_one A.le)]
  cases b <;> cases d <;> simp only [det,bias,Bool.false_eq_true,if_false,if_true] <;> intro h
  · exact different.elim (· rfl) (fun no => no (eqexp (by linear_combination -h)))
  · linarith only [show 2*(2:ℤ)^i*2^j-2^i-2^j=0 by linear_combination -h,pos]
  · linarith only [show 2*(2:ℤ)^i*2^j-2^i-2^j=0 by linear_combination h,pos]
  · exact different.elim (· rfl) (fun no => no (eqexp (by linear_combination h)))

private lemma affine {q : ℕ} (b : Bool) (i : ℕ) (x : ZMod q) :
    value b i x = (2:ZMod q)^i*x + (bias b i : ℤ) := by
  cases b <;> simp [value,fixed,bias] <;> ring

private lemma collision {q : ℕ} {b d : Bool} {i j : ℕ} {x : ZMod q}
    (h : value b i x=0) (e : value d j x=0) : (det b i d j : ZMod q)=0 := by
  rw [affine] at h e
  simp only [det,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  linear_combination (2:ZMod q)^j*h-(2:ZMod q)^i*e

private lemma no_collision {q : ℕ} {b d : Bool} {i j : ℕ} {x : ZMod q}
    (hi : 0 < i) (different : b≠d ∨ i≠j) (big : (det b i d j).natAbs < q)
    (h : value b i x=0) : value d j x≠0 := by
  intro e
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (collision h e)
  have dvd : q ∣ (det b i d j).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr dv
  exact (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (det_ne hi different)) dvd)) big

private lemma squarefree_model (b d : Bool) (j : ℕ) (short : d ≠ b → j < 5) :
    Squarefree (value d j (fixed b ℤ)).natAbs := by
  by_cases same : d=b
  · subst d; cases b <;> simp [value,fixed]
  · have bound := short same
    cases b <;> cases d <;> simp_all only [ne_eq,not_true_eq_false,false_implies] <;>
      interval_cases j <;> decide +kernel

private lemma model_nonzero {q : ℕ} (hq : q.Prime) (b d : Bool) (j : ℕ) (short : d ≠ b → j < 5) :
    value d j (fixed b (ZMod (q^2))) ≠ 0 := by
  intro h
  have cast : ((value d j (fixed b ℤ):ℤ):ZMod (q^2))=0 := by
    rw [←h]
    cases b <;> cases d <;> simp [value,fixed] <;> ring
  have di := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp cast
  have dn : q^2 ∣ (value d j (fixed b ℤ)).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr di
  exact Nat.squarefree_iff_prime_squarefree.mp (squarefree_model b d j short) q hq (by simpa [sq] using dn)

private lemma two_coprime_square {q : ℕ} (hq : q.Prime) (h : 2<q) : Nat.Coprime 2 (q^2) :=
  ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)).pow_right 2

private lemma root_mod_prime {q : ℕ} (hq : q.Prime) (q2 : 2<q) (b : Bool) (i : ℕ) :
    value b i (root b (q^2) i : ZMod q)=0 := by
  let : NeZero (q^2) := .of_pos (pow_pos hq.pos _)
  let f := ZMod.castHom (dvd_pow_self q (by decide : 2≠0)) (ZMod q)
  have h := congrArg f (root_spec b (two_coprime_square hq q2) i)
  cases b <;> simpa only [value,fixed,Bool.false_eq_true,if_false,if_true,map_add,map_mul,
    map_pow,map_sub,map_neg,map_natCast,map_one,map_ofNat,map_zero] using h

private lemma root_unit {q : ℕ} (hq : q.Prime) (q2 : 2<q) {b : Bool} {i : ℕ} (hi : 0 < i)
    (large : (det b i b 0).natAbs < q) : (root b (q^2) i).Coprime q := by
  apply Nat.Coprime.symm
  apply hq.coprime_iff_not_dvd.mpr
  intro dv
  have zero := (ZMod.natCast_eq_zero_iff ..).mpr dv
  apply no_collision hi (Or.inr hi.ne') large (root_mod_prime hq q2 b i)
  simp [value,zero]

open Finset

private structure Stops (k : Bool → ℕ) (K : ℕ) where
  q : Bool → ℕ
  prime : ∀ b, (q b).Prime
  odd : ∀ b, 2 < q b
  sep : ∀ b d j, j ≤ K → (det b (k b) d j).natAbs < q b
  distinct : q false ≠ q true

private lemma choose_stops (k : Bool → ℕ) (K : ℕ) : Nonempty (Stops k K) := by
  let row (b : Bool) (j : ℕ) := (det b (k b) false j).natAbs + (det b (k b) true j).natAbs
  let B (b : Bool) := ∑ j ∈ range (K+1), row b j
  obtain ⟨t,ht,pt⟩ := Nat.exists_infinite_primes (B false+B true+3)
  obtain ⟨u,hu,pu⟩ := Nat.exists_infinite_primes (t+1)
  refine ⟨⟨(fun b => if b then u else t),?_,?_,?_,by simp; omega⟩⟩
  · rintro (_|_) <;> assumption
  · rintro (_|_) <;> simp <;> omega
  · intro b d j hj
    have h : row b j ≤ B b := single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    cases b <;> cases d <;> simp only [Bool.false_eq_true,if_false,if_true] <;> dsimp only [row] at h <;> omega

private lemma unit_fixed (b : Bool) {q : ℕ} (hq : q.Prime) :
    (fixed b (ZMod (q^2))).val.Coprime q := by
  apply Nat.Coprime.symm
  apply hq.coprime_iff_not_dvd.mpr
  intro h
  have eq := (ZMod.natCast_eq_zero_iff ..).mpr h
  let f := ZMod.castHom (dvd_pow_self q (by decide : 2≠0)) (ZMod q)
  let : NeZero (q^2) := .of_pos (pow_pos hq.pos _)
  have mapval (x : ZMod (q^2)) : f x = (x.val : ZMod q) := by
    have e : (x.val : ZMod (q^2))=x := ZMod.natCast_zmod_val x
    exact (congrArg f e.symm).trans (map_natCast f _)
  have := mapval (fixed b (ZMod (q^2)))
  let : Fact q.Prime := ⟨hq⟩
  cases b <;> simp only [fixed,Bool.false_eq_true,if_false,if_true,map_one,map_neg] at this eq <;>
    simp_all

private lemma small_crt (R : ℕ) (a : ℕ → ℕ) (unit : ∀ q ∈ R.primesLE, (a q).Coprime q) :
    ∃ m B : ℕ, 0 < m ∧ B.Coprime m ∧ (∀ q, q.Prime → R < q → m.Coprime q) ∧
      ∀ p, p ≡ B [MOD m] → ∀ q ∈ R.primesLE, p ≡ a q [MOD q^2] := by
  classical
  let Q := R.primesLE
  have prime_mem {q} (hq : q∈Q) := (Nat.mem_primesLE.mp hq).2
  let moduli (q : ℕ) := q^2
  let m := ∏ q ∈ Q, moduli q
  let B := Nat.chineseRemainderOfFinset a moduli Q
    (fun q hq => pow_ne_zero 2 (prime_mem hq).ne_zero)
    (fun q hq v hv hne => (((Nat.coprime_primes (prime_mem hq) (prime_mem hv)).mpr hne).pow_left 2).pow_right 2)
  have hsub {q} (hq : q∈Q) : q^2 ∣ m := dvd_prod_of_mem moduli hq
  refine ⟨m,B.val,prod_pos (fun q hq => pow_pos (prime_mem hq).pos 2),
    Nat.Coprime.prod_right (fun q hq => ?_),fun q hq hlarge => ?_,?_⟩
  · exact (show B.val.Coprime q from ((B.property q hq).of_dvd
      (dvd_pow_self q (by decide : 2≠0))).gcd_eq.trans (unit q hq)).pow_right 2
  · apply Nat.Coprime.symm
    exact Nat.Coprime.prod_right fun v hv => ((Nat.coprime_primes hq (prime_mem hv)).mpr
      (by have := (Nat.mem_primesLE.mp hv).1; omega)).pow_right 2
  · intro p hp q hq
    exact (hp.of_dvd (hsub hq)).trans (B.property q hq)

private lemma local_progression (k : Bool → ℕ) {K : ℕ} (pos : ∀ b, 0 < k b)
    (leK : ∀ b, k b ≤ K) (long : Bool) (short : ∀ b, b≠long → k b≤5)
    (T : Stops k K) (R : ℕ) (incl : ∀ b, T.q b ≤ R) :
    ∃ m B : ℕ, 0 < m ∧ B.Coprime m ∧ (∀ q, q.Prime → R < q → m.Coprime q) ∧
      ∀ p, 0 < p → p ≡ B [MOD m] →
        (∀ b, (T.q b)^2 ∣ term b p (k b)) ∧
        ∀ b j, j < k b → ∀ q, q.Prime → q ≤ R → ¬q^2 ∣ term b p j := by
  classical
  let a (q : ℕ) := if q=T.q false then root false (q^2) (k false)
    else if q=T.q true then root true (q^2) (k true) else (fixed long (ZMod (q^2))).val
  have chosen (b : Bool) : a (T.q b) = root b ((T.q b)^2) (k b) := by
    cases b <;> simp [a,T.distinct.symm]
  have unit (q : ℕ) (hq : q ∈ R.primesLE) : (a q).Coprime q := by
    by_cases h : ∃ b, q=T.q b
    · obtain ⟨b,rfl⟩ := h
      rw [chosen]
      exact root_unit (T.prime b) (T.odd b) (pos b) (T.sep b b 0 (Nat.zero_le _))
    · push Not at h
      simpa [a,h] using unit_fixed long (Nat.prime_of_mem_primesLE hq)
  obtain ⟨m,B,hm,hB,others,hit⟩ := small_crt R a unit
  refine ⟨m,B,hm,hB,others,?_⟩
  intro p pp congr
  have chosen_hit (b : Bool) : p ≡ root b ((T.q b)^2) (k b) [MOD (T.q b)^2] := by
    rw [←chosen]; exact hit p congr _ (Nat.mem_primesLE.mpr ⟨incl b,T.prime b⟩)
  constructor
  · intro b
    let : NeZero ((T.q b)^2) := .of_pos (pow_pos (T.prime b).pos _)
    exact (root_iff b pp (two_coprime_square (T.prime b) (T.odd b)) _).mpr (chosen_hit b)
  · intro b j hj q hq bound dv
    have ev := (ZMod.natCast_eq_zero_iff ..).mpr dv
    rw [cast_term b pp] at ev
    by_cases h : ∃ d, q=T.q d
    · obtain ⟨d,rfl⟩ := h
      have div := (dvd_pow_self (T.q d) (by decide : 2≠0)).trans dv
      have ev' := (ZMod.natCast_eq_zero_iff ..).mpr div
      rw [cast_term b pp] at ev'
      have eq := (ZMod.natCast_eq_natCast_iff ..).mpr ((chosen_hit d).of_dvd
        (dvd_pow_self (T.q d) (by decide : 2≠0)))
      rw [eq] at ev'
      have distinct : d≠b ∨ k d≠j := by
        by_cases h : d=b
        · subst d; exact Or.inr hj.ne.symm
        · exact Or.inl h
      exact no_collision (pos d) distinct (T.sep d b j (hj.le.trans (leK b)))
        (root_mod_prime (T.prime d) (T.odd d) d (k d)) ev'
    · push Not at h
      have eq := (ZMod.natCast_eq_natCast_iff ..).mpr (hit p congr q (Nat.mem_primesLE.mpr ⟨bound,hq⟩))
      let : NeZero (q^2) := .of_pos (pow_pos hq.pos _)
      simp only [a,if_neg (h false),if_neg (h true),ZMod.natCast_zmod_val] at eq
      rw [eq] at ev
      exact model_nonzero hq long b j (fun h => hj.trans_le (short b h)) ev

private lemma large_root_unit {q : ℕ} (hq : q.Prime) (q2 : 2<q) (b : Bool) {i : ℕ}
    (hi : 0 < i) (large : 2^i < q) : (root b (q^2) i).Coprime q := by
  have castBound : (2:ℤ)^i < (q:ℤ) := by exact_mod_cast large
  have positive : 1 ≤ (2:ℤ)^i := one_le_pow₀ (by decide)
  apply root_unit hq q2 hi
  cases b <;> simp only [det,bias,Bool.false_eq_true,if_false,if_true,pow_zero,one_mul,
    sub_self,mul_zero,sub_zero]
  · rw [←Int.natAbs_neg]
    simp only [neg_sub]
    omega
  · omega

private lemma realize (k : Bool → ℕ) (pos : ∀ b, 0 < k b) (long : Bool)
    (short : ∀ b, b≠long → k b≤5) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u≠v ∧
      {p : ℕ | p.Prime ∧ (∀ b, FirstSquareSite b p (k b)) ∧
        u^2 ∣ term true p (k true) ∧ v^2 ∣ term false p (k false)}.Infinite := by
  classical
  let K := max (k true) (k false)
  have leK (b : Bool) : k b≤K := by cases b <;> simp [K]
  obtain ⟨T⟩ := choose_stops k K
  let R := max (max (T.q true) (T.q false)) (max (2^K) (max (4*(K+K)) 3))
  have incl (b : Bool) : T.q b ≤ R := by
    apply le_trans _ (le_max_left ..)
    cases b <;> simp
  have powR : 2^K ≤ R := (le_max_left ..).trans (le_max_right ..)
  have sieveR : 4*(K+K) ≤ R := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have threeR : 3 ≤ R := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨m,B,hm,hB,others,locally⟩ := local_progression k pos leK long short T R incl
  let : NeZero m := ⟨hm.ne'⟩
  let side (a : Fin (K+K)) := decide (a.val < K)
  let ix (a : Fin (K+K)) := if a.val < K then a.val+1 else a.val-K+1
  have bounds (a : Fin (K+K)) : 0 < ix a ∧ ix a ≤ K := by
    have := a.isLt
    dsimp [ix]; split <;> omega
  let residues (i : Fin (K+K)) (q : ℕ) := root (side i) (q^2) (ix i)
  have unit (i : Fin (K+K)) (q : ℕ) (hq : q.Prime) (big : R<q) : (residues i q).Coprime q := by
    have bound := Nat.pow_le_pow_right (by decide : 0<2) (bounds i).2
    exact large_root_unit hq (by omega) _ (bounds i).1 (by omega)
  have inf := SquarefreeAtPrimes.infinitely_many_avoiding_squares hB (by omega : 0<R)
    sieveR (2^(K+1)) residues others unit
  refine ⟨T.q true,T.q false,T.prime true,T.prime false,T.distinct.symm,inf.mono ?_⟩
  rintro p ⟨hp,congr,avoid⟩
  obtain ⟨stop,small⟩ := locally p hp.pos congr
  refine ⟨hp,fun b => ⟨pos b,?_,?_⟩,stop true,stop false⟩
  · intro j hj
    cases j with
    | zero => cases b <;> simpa [term,firstKindTerm,secondKindTerm] using hp.squarefree
    | succ j =>
      apply Nat.squarefree_iff_prime_squarefree.mpr
      intro q hq hd
      have div : q^2 ∣ term b p (j+1) := by simpa only [sq] using hd
      by_cases bound : q≤R
      · exact small b (j+1) hj q hq bound div
      have q2 : 2<q := by omega
      let : NeZero (q^2) := .of_pos (pow_pos hq.pos _)
      have jK := hj.le.trans (leK b)
      have size : q^2 ≤ 2^(K+1)*p := calc
        q^2 ≤ term b p (j+1) := Nat.le_of_dvd (term_bounds b hp.pos _).1 div
        _ ≤ 2^(j+1)*(p+1) := by have := (term_bounds b hp.pos (j+1)).2;omega
        _ ≤ 2^K*(2*p) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) jK) (by have := hp.pos; omega)
        _ = _ := by rw [pow_succ]; ring
      have cl := (root_iff b hp.pos (two_coprime_square hq q2) _).mp div
      cases b with
      | true =>
        let i : Fin (K+K) := ⟨j,by omega⟩
        apply avoid i q hq (by omega) size
        simpa [i,residues,side,ix,show j<K by omega] using cl
      | false =>
        let i : Fin (K+K) := ⟨K+j,by omega⟩
        apply avoid i q hq (by omega) size
        simpa [i,residues,side,ix] using cl
  · intro free
    exact Nat.squarefree_iff_prime_squarefree.mp free (T.q b) (T.prime b) (by simpa only [sq] using stop b)

/-- Complete joint support of the first individual square obstructions.
The same two distinct stopping primes work at infinitely many prime seeds. -/
theorem joint_first_square_iff (r s : ℕ) (hr : 0<r) (hs : 0<s) :
    (∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u≠v ∧
      {p : ℕ | p.Prime ∧ FirstSquareSite true p r ∧ FirstSquareSite false p s ∧
        u^2 ∣ firstKindTerm p r ∧ v^2 ∣ secondKindTerm p s}.Infinite) ↔ min r s ≤ 5 := by
  constructor
  · rintro ⟨_,_,_,_,_,inf⟩
    obtain ⟨p,hp,h₁,h₂,_⟩ := inf.nonempty
    exact min_first_square_site_le_five hp h₁ h₂
  · intro bound
    let k (b : Bool) := if b then r else s
    let long := decide (s≤r)
    have pos (b : Bool) : 0<k b := by cases b <;> assumption
    have short (b : Bool) (ne : b≠long) : k b≤5 := by
      cases b <;> simp [long,k] at ne ⊢ <;> omega
    obtain ⟨u,v,pu,pv,ne,inf⟩ := realize k pos long short
    exact ⟨u,v,pu,pv,ne,inf.mono (by rintro p ⟨hp,sites,hu,hv⟩; exact ⟨hp,sites true,sites false,hu,hv⟩)⟩

/-- The uniform fifth-site bound is attained on both sides at the same seed. -/
theorem sharp_at_seventeen : FirstSquareSite true 17 5 ∧ FirstSquareSite false 17 5 := by
  have each (b : Bool) : FirstSquareSite b 17 5 := by
    refine ⟨by decide,?_,?_⟩
    · intro j hj
      cases b <;> interval_cases j <;> decide +kernel
    · cases b <;> decide +kernel
  exact ⟨each true,each false⟩

#print axioms early_nine
#print axioms min_first_square_site_le_five
#print axioms joint_first_square_iff
#print axioms sharp_at_seventeen
end CunninghamChain.JointSquareSites
