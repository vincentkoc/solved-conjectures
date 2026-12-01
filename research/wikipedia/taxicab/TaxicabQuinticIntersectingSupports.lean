import TaxicabQuinticUnitaryPart

/-! The unitary prime supports form a pairwise intersecting antichain for a fixed value. -/
namespace Taxicab.FifthPowerFactors

structure Primitive (x : ℕ) (z : ℕ × ℕ) : Prop where
  pos : 0<z.1
  sorted : z.1 ≤ z.2
  value : z.1^5+z.2^5=x
  cop : z.1.Coprime z.2

abbrev key (z : ℕ × ℕ) := part z.1 z.2
abbrev span (z : ℕ × ℕ) := z.1+z.2

private theorem coupled {x : ℕ} {z w : ℕ × ℕ} (hz : Primitive x z) (hw : Primitive x w) :
    key z * span z = key w * span w := by
  rw [part_times_sum,part_times_sum,hz.value,hw.value]

theorem equal_of_part_dvd {x : ℕ} {z w : ℕ × ℕ} (hz : Primitive x z) (hw : Primitive x w)
    (h : key z ∣ key w) : z=w := by
  have e := coupled hz hw
  have v := hz.value.trans hw.value.symm
  have wpos := hw.pos
  have zpos := hz.pos
  have bound := pair_sum_lt_twice (by omega : 0<w.1+w.2) v
  obtain ⟨k,hk⟩ := h
  have pos : 0<key z := by
    by_contra! h
    have h0 : key z=0 := by omega
    have ru := restore_part z.1 z.2
    change key z * _ = _ at ru
    rw [h0,zero_mul] at ru
    have val := product_cofactor z.1 z.2
    rw [← ru,mul_zero] at val
    have := pow_pos zpos 5
    omega
  rw [hk,Nat.mul_assoc] at e
  have sums := Nat.eq_of_mul_eq_mul_left pos e
  change z.1+z.2=k*(w.1+w.2) at sums
  have kl : k<2 := by
    by_contra! h
    have := Nat.mul_le_mul_right (w.1+w.2) h
    omega
  have nz : k≠0 := by rintro rfl; simp at sums; omega
  rw [show k=1 by omega,one_mul] at sums
  obtain ⟨l,r⟩ := unique_at_sum hz.sorted hw.sorted sums v
  exact Prod.ext l r

theorem equal_of_support_subset {x : ℕ} {z w : ℕ × ℕ}
    (hz : Primitive x z) (hw : Primitive x w)
    (incl : ∀ p, p.Prime → p ∣ key z → p ∣ key w) : z=w := by
  have cop : (key z).Coprime (span w) := Nat.coprime_of_dvd
    fun p hp d => (part_prime hw.cop hp (incl p hp d)).2.1
  exact equal_of_part_dvd hz hw (cop.dvd_of_dvd_mul_right (Dvd.intro _ (coupled hz hw)))

theorem shared_prime {x : ℕ} {z w : ℕ × ℕ} (hz : Primitive x z) (hw : Primitive x w) (large : 2<x) :
    ∃ p, p.Prime ∧ p ∣ key z ∧ p ∣ key w := by
  apply Nat.Prime.not_coprime_iff_dvd.mp
  intro cop
  have e := coupled hz hw
  have d : key z ∣ span w := cop.dvd_of_dvd_mul_left (Dvd.intro _ e)
  have d' : key w ∣ span z := cop.symm.dvd_of_dvd_mul_left (Dvd.intro _ e.symm)
  have sz := hz.sorted
  have sw := hw.sorted
  have zp := hz.pos
  have wp := hw.pos
  have l := sum_lt_part zp (by omega : 0<z.2) (hz.value ▸ large)
  have r := sum_lt_part wp (by omega : 0<w.2) (hw.value ▸ large)
  have hl := Nat.le_of_dvd (by dsimp [span]; omega : 0<span w) d
  have hr := Nat.le_of_dvd (by dsimp [span]; omega : 0<span z) d'
  change span z < key z at l
  change span w < key w at r
  omega

theorem three_primes {x : ℕ} {z w : ℕ × ℕ} (hz : Primitive x z) (hw : Primitive x w) (ne : z≠w) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
      p ∣ x ∧ q ∣ x ∧ r ∣ x ∧ 5 ∣ p-1 ∧ 5 ∣ q-1 ∧ 5 ∣ r-1 := by
  have little {v : ℕ × ℕ} (hv : Primitive x v) (h : x≤2) : v=(1,1) := by
    have p := hv.pos
    have s := hv.sorted
    have e := hv.value
    have a := Nat.le_pow (by decide : 0<5) (a:=v.1)
    have b := Nat.le_pow (by decide : 0<5) (a:=v.2)
    exact Prod.ext (by change v.1=1; omega) (by change v.2=1; omega)
  have big : 2<x := by
    by_contra! small
    exact ne ((little hz small).trans (little hw small).symm)
  have distinct {v t : ℕ × ℕ} (hv : Primitive x v) (ht : Primitive x t) (different : v≠t) :
      ∃ q, q.Prime ∧ q ∣ key v ∧ ¬q ∣ key t := by
    by_contra! hh
    exact different (equal_of_support_subset hv ht hh)
  obtain ⟨p,hp,l,r⟩ := shared_prime hz hw big
  obtain ⟨q,hq,qz,qw⟩ := distinct hz hw ne
  obtain ⟨t,ht,tw,tz⟩ := distinct hw hz ne.symm
  obtain ⟨dp,_,mp⟩ := part_prime hz.cop hp l
  obtain ⟨dq,_,mq⟩ := part_prime hz.cop hq qz
  obtain ⟨dt,_,mt⟩ := part_prime hw.cop ht tw
  exact ⟨p,q,t,hp,hq,ht,fun h => qw (h ▸ r),fun h => tz (h ▸ l),fun h => qw (h ▸ tw),
    hz.value ▸ dp,hz.value ▸ dq,hw.value ▸ dt,mp,mq,mt⟩

#print axioms Taxicab.FifthPowerFactors.equal_of_support_subset
#print axioms Taxicab.FifthPowerFactors.shared_prime
#print axioms Taxicab.FifthPowerFactors.three_primes
end Taxicab.FifthPowerFactors
