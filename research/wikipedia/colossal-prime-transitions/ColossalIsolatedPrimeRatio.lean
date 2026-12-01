import ColossalFirstThreshold

/-! An isolated first-prime transition gives a prime ratio in the original weak sequence. -/

set_option pp.fullNames true

open Real

namespace ColossallyAbundantNumber.PrimeTransitions

def IsolatedFirst (p : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q≠p → ∀ j : ℕ, (q:ℝ)^(first p) ≠ marginal q j

private theorem first_weight {p : ℕ} (hp : p.Prime) : weight (first p) p = 1 := by
  have e := weight_step hp 0 (first p)
  simp only [Nat.zero_add,pow_one,pow_zero,weight_one,one_mul,←prime_first_eq hp.one_lt] at e
  have nz : (p:ℝ)^(first p) ≠ 0 := (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos : (0:ℝ)<p) _).ne'
  exact (mul_left_inj' nz).mp
    (by simpa only [one_mul] using e)

private theorem two_weight {p : ℕ} (hp : 2<p) : 1 < weight (first p) 2 := by
  have e := weight_step Nat.prime_two 0 (first p)
  simp only [Nat.zero_add,pow_one,pow_zero,weight_one,one_mul,←prime_first_eq (by decide : 1<2)] at e
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) (first_decreases (by decide) hp)
  apply lt_of_mul_lt_mul_right (a:=((2:ℝ)^first p)) _ (by positivity)
  norm_num only [Nat.cast_ofNat] at e
  rw [one_mul,e]
  exact h

private theorem first_exponent {p n : ℕ} (hp : p.Prime) (hn : PositiveMaximum (first p) n) :
    n.factorization p ≤ 1 := by
  by_contra! many
  let j := n.factorization p-1
  have succ : n.factorization p=j+1 := by dsimp [j]; omega
  have jp : 0<j := by omega
  have loc := local_maximum hn hp j
  rw [succ] at loc
  have e := weight_step hp j (first p)
  have m := marginal_antitone hp jp
  rw [←prime_first_eq hp.one_lt] at m
  have rpos := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos : 0<(p:ℝ)) (first p)
  have wpos := weight_pos (pow_pos hp.pos j) (first p)
  have cmp := mul_le_mul_of_nonneg_right loc rpos.le
  rw [e] at cmp
  exact (not_lt_of_ge cmp) (mul_lt_mul_of_pos_left m wpos)

private theorem same_away {p q m n : ℕ} (isol : IsolatedFirst p) (hq : q.Prime) (ne : q≠p)
    (hm : PositiveMaximum (first p) m) (hn : PositiveMaximum (first p) n) :
    m.factorization q=n.factorization q := by
  rcases lt_trichotomy (m.factorization q) (n.factorization q) with l|e|g
  · exact ((isol q hq ne _) (unequal_exponents hm hn hq l).1).elim
  · exact e
  · exact ((isol q hq ne _) (unequal_exponents hn hm hq g).1).elim

/-- Every prime above two whose first threshold is isolated occurs as a consecutive
ratio. Its smaller endpoint is coprime to the prime. -/
theorem realizes_prime {p : ℕ} (hp : p.Prime) (gt : 2<p) (isol : IsolatedFirst p) :
    ∃ m : ℕ, ¬p ∣ m ∧ AreConsecutiveColossallyAbundant m (p*m) := by
  obtain ⟨n,hn⟩ := exists_positive_maximum (first_pos hp.one_lt)
  let u := n / p^(n.factorization p)
  have hu : 0<u := Nat.ordCompl_pos p hn.1.ne'
  have cop : p.Coprime u := Nat.coprime_ordCompl hp hn.1.ne'
  have prod : p^(n.factorization p)*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have lim := first_exponent hp hn
  have w : weight (first p) (p^(n.factorization p))=1 := by
    rcases (show n.factorization p=0 ∨ n.factorization p=1 by omega) with h|h
    · simp [h,weight_one]
    · simpa only [h,pow_one] using first_weight hp
  have eqn : weight (first p) n=weight (first p) u := by
    calc
      _ = weight (first p) (p^(n.factorization p)*u) := congrArg _ prod.symm
      _ = _ := by rw [weight_mul _ (cop.pow_left _),w,one_mul]
  have um : PositiveMaximum (first p) u := ⟨hu,fun k hk => eqn ▸ hn.2 k hk⟩
  have ue : 1<u := by
    by_contra! low
    have x := um.2 2 (by decide)
    rw [show u=1 by omega,weight_one] at x
    exact (two_weight gt).not_ge x
  have vp : weight (first p) (p*u)=weight (first p) u := by rw [weight_mul _ cop,first_weight hp,one_mul]
  have pp := hp.pos
  have vm : PositiveMaximum (first p) (p*u) := ⟨mul_pos pp hu,fun k hk => vp ▸ um.2 k hk⟩
  have uv : u<p*u := by nlinarith only [Nat.mul_le_mul_right u hp.two_le,hu]
  have weak (z : ℕ) (a : 1<z) (mz : PositiveMaximum (first p) z) : Maximizes (first p) z :=
    ⟨a,fun k hk => mz.2 k (by omega)⟩
  refine ⟨u,hp.coprime_iff_not_dvd.mp cop,consecutive_of_common (first_pos hp.one_lt) uv
    (weak _ ue um) (weak _ (ue.trans uv) vm) ?_⟩
  intro z l r hz
  have mz : PositiveMaximum (first p) z :=
    ⟨by omega,fun k hk => (um.2 k hk).trans (hz.2 u ue)⟩
  have bounds := first_exponent hp mz
  have uz : u.factorization p=0 := Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp cop)
  have vz : (p*u).factorization p=1 := by rw [Nat.factorization_mul hp.ne_zero hu.ne']; simp [hp.factorization,uz]
  have identify (x : ℕ) (hx : PositiveMaximum (first p) x) (e : z.factorization p=x.factorization p) : z=x := by
    apply Nat.eq_of_factorization_eq mz.1.ne' hx.1.ne'
    intro q
    by_cases qpr : q.Prime
    · by_cases same : q=p
      · simpa only [same] using e
      · exact same_away isol qpr same mz hx
    · simp [Nat.factorization_eq_zero_of_not_prime _ qpr]
  rcases (show z.factorization p=0 ∨ z.factorization p=1 by omega) with e|e
  · exact l.ne' (identify u um (e.trans uz.symm))
  · exact r.ne (identify (p*u) vm (e.trans vz.symm))

end ColossallyAbundantNumber.PrimeTransitions

#print axioms ColossallyAbundantNumber.PrimeTransitions.realizes_prime
