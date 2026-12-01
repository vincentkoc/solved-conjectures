import TaxicabQuinticGcdLayers

/-! Restrictions on unrestricted fifth-power taxicab witnesses. -/
namespace Taxicab.FifthPowerFactors
open Finset

private theorem eligible_mono {x y : ℕ} (dv : y ∣ x) (hx : x≠0) : eligible y ⊆ eligible x := by
  intro p hp
  obtain ⟨prime,mod⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨Nat.primeFactors_mono dv hx prime,mod⟩

theorem layer_bound {x n : ℕ} (few : (eligible x).card≤2) (h : IsTaxicabFor' 5 2 n x) :
    n≤(layers x).card := by
  have bound := (original_multiplicity _ _).mp h
  rw [exact_layers] at bound
  have per (d : ℕ) (hd : d∈layers x) : (primitiveReps (x/d^5)).card≤1 := by
    obtain ⟨hdiv,dvd⟩ := mem_filter.mp hd
    have incl := eligible_mono (Nat.div_dvd_of_dvd dvd) (Nat.mem_divisors.mp hdiv).2
    have sz := card_le_card incl
    by_contra! two
    have := at_least_three two
    omega
  exact bound.trans (by simpa using (sum_le_sum per :
    ∑ d ∈ layers x,(primitiveReps (x/d^5)).card ≤ ∑ _d ∈ layers x, 1))

theorem fifth_power_or_three {x : ℕ} (h : IsTaxicabFor' 5 2 2 x) :
    (∃ p : ℕ, p.Prime ∧ p^5 ∣ x) ∨ 3≤(eligible x).card := by
  by_cases many : 3≤(eligible x).card
  · exact Or.inr many
  · have count := layer_bound (by omega : (eligible x).card≤2) h
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1<(layers x).card by omega)
    have other {d : ℕ} (hd : d∈layers x) (hn : d≠1) :
        ∃ p : ℕ, p.Prime ∧ p^5 ∣ x := by
      obtain ⟨q,hq,dv⟩ := Nat.exists_prime_and_dvd hn
      exact ⟨q,hq,(pow_dvd_pow_of_dvd dv 5).trans (mem_filter.mp hd).2⟩
    exact Or.inl (if aa : a=1 then other hb (by omega) else other ha aa)

private theorem one_small {y : ℕ} {v : ℕ × ℕ} (hv : Primitive y v)
    (empty : (eligible y).card=0) : v=(1,1) := by
  have small : y≤2 := by
    by_contra! big
    have p := hv.pos
    have s := hv.sorted
    have upper := sum_lt_part p (by omega : 0<v.2) (hv.value ▸ big)
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (by omega : part v.1 v.2 ≠ 1)
    have hit := eligible_of_key hv hq dq
    exact (card_pos.mpr ⟨q,hit⟩).ne' empty
  have l := Nat.le_pow (a:=v.1) (by decide : 0<5)
  have r := Nat.le_pow (a:=v.2) (by decide : 0<5)
  have s := hv.sorted
  have p := hv.pos
  have e := hv.value
  exact Prod.ext (by change v.1=1; omega) (by change v.2=1; omega)

private theorem diagonal {x : ℕ} (empty : (eligible x).card=0) {z : ℕ × ℕ} (hz : z∈reps x) :
    z.1=z.2 := by
  obtain ⟨p,s,v⟩ := mem_reps.mp hz
  have xp : x≠0 := by rw [← v]; positivity
  let d := z.1.gcd z.2
  have dp : 0<d := Nat.gcd_pos_of_pos_left _ p
  obtain ⟨a,b,cop,ha,hb⟩ := Nat.exists_coprime z.1 z.2
  change z.1=a*d at ha
  change z.2=b*d at hb
  let y := a^5+b^5
  have yv : y*d^5=x := by rw [← v,ha,hb]; dsimp [y]; ring
  have incl := card_le_card (eligible_mono (Dvd.intro _ yv) xp)
  have pp : 0<a := by by_contra! no; rw [show a=0 by omega,zero_mul] at ha; omega
  have ab : a≤b := Nat.le_of_mul_le_mul_right (ha ▸ hb ▸ s) dp
  have eq := one_small (v:=(a,b)) (y:=y) ⟨pp,ab,rfl,cop⟩ (by omega)
  have e : a=b := by
    have aa := congrArg Prod.fst eq
    have bb := congrArg Prod.snd eq
    change a=1 at aa
    change b=1 at bb
    omega
  rw [ha,hb,e]

theorem no_eligible_classification {x : ℕ} (empty : (eligible x).card=0) :
    (IsTaxicabFor' 5 2 1 x ↔ ∃ d : ℕ, 0<d ∧ x=2*d^5) ∧ ¬ IsTaxicabFor' 5 2 2 x := by
  simp only [original_multiplicity]
  constructor
  · constructor
    · intro h
      obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0<(reps x).card)
      have eq := diagonal empty hz
      obtain ⟨p,_,val⟩ := mem_reps.mp hz
      exact ⟨z.1,p,by rw [← eq] at val; omega⟩
    · rintro ⟨d,pos,rfl⟩
      exact card_pos.mpr ⟨(d,d),mem_reps.mpr ⟨pos,le_refl _,by change d^5+d^5=2*d^5; omega⟩⟩
  · intro h
    obtain ⟨z,hz,w,hw,ne⟩ := one_lt_card.mp (show 1<(reps x).card by omega)
    have l := diagonal empty hz
    have r := diagonal empty hw
    have left := (mem_reps.mp hz).2.2
    have right := (mem_reps.mp hw).2.2
    rw [← l] at left
    rw [← r] at right
    have pp : z.1^5=w.1^5 := by omega
    have eq := (Nat.pow_left_inj (by decide : 5≠0)).mp pp
    exact ne (Prod.ext eq (by omega))

#print axioms Taxicab.FifthPowerFactors.layer_bound
#print axioms Taxicab.FifthPowerFactors.fifth_power_or_three
#print axioms Taxicab.FifthPowerFactors.no_eligible_classification
end Taxicab.FifthPowerFactors
