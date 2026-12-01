import HosoyaNormDyadicMatrix
import HosoyaProgressionFixedCounts

/-! A full offset fibre detects a linear congruence in the translations. -/
namespace Arxiv.«2211.10788».NormEuler
open OddHosoyaAction Finset
open scoped Classical
noncomputable section

theorem offset_full {n : ℕ} [NeZero n] (M : Motion n) (r : ℕ) :
    M.offsetFixed r=n ↔ M.slope=1 ∧ (r:ZMod n)*M.source=M.target := by
  have card : (univ : Finset (ZMod n)).card=n := by rw [card_univ,ZMod.card]
  change (univ.filter _).card=n ↔ _
  conv_lhs => rhs;rw [←card]
  rw [card_filter_eq_iff]
  simp only [mem_univ,forall_const,Motion.offsetIndex]
  constructor
  · intro h
    have tr : (r:ZMod n)*M.source=M.target := sub_eq_zero.mp (by simpa using h 0)
    refine ⟨Units.ext ?_,tr⟩
    simpa [tr] using h 1
  · rintro ⟨one,tr⟩ i
    simp [one,tr]

theorem modular_multiple {n x y : ℕ} [NeZero n] :
    (∃ r : Fin n, (r.val:ZMod n)*x=y) ↔ x.gcd n∣y := by
  let d := x.gcd n
  have dn : d∣n := Nat.gcd_dvd_right x n
  have dx : d∣x := Nat.gcd_dvd_left x n
  constructor
  · rintro ⟨r,eq⟩
    have low := congrArg (ZMod.castHom dn (ZMod d)) eq
    simp only [map_mul,map_natCast,(ZMod.natCast_eq_zero_iff ..).mpr dx,mul_zero] at low
    exact (ZMod.natCast_eq_zero_iff ..).mp low.symm
  · rintro ⟨t,ht⟩
    let f := Int.castRingHom (ZMod n)
    have bez := congrArg f (Nat.gcd_eq_gcd_ab x n)
    simp only [map_add,map_mul,map_natCast,ZMod.natCast_self,zero_mul,add_zero] at bez
    let u : ZMod n := (t:ZMod n)*f (x.gcdA n)
    refine ⟨⟨u.val,ZMod.val_lt u⟩,?_⟩
    rw [ZMod.natCast_zmod_val,ht,Nat.cast_mul,bez]
    dsimp [u];ring

theorem offset_bank {n : ℕ} [NeZero n] (M : Motion n) :
    (∃ r : Fin n,M.offsetFixed r.val=n) ↔
      M.slope=1 ∧ M.source.val.gcd n∣M.target.val := by
  simp_rw [offset_full]
  rw [←modular_multiple]
  simp only [ZMod.natCast_zmod_val,exists_and_left]

theorem dyadic_gcd {x y j N : ℕ} (depth : j<N) (yd : 2^j∣y) (yn : ¬2^(j+1)∣y) :
    x.gcd (2^N)∣y ↔ ¬2^(j+1)∣x := by
  obtain ⟨k,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right x (2^N))
  constructor
  · intro d xd
    exact yn ((Nat.dvd_gcd xd (pow_dvd_pow 2 depth)).trans d)
  · intro xn
    have le : k≤j := by
      by_contra! lt
      exact xn ((pow_dvd_pow 2 lt).trans (eq ▸ Nat.gcd_dvd_left x (2^N)))
    rw [eq];exact (pow_dvd_pow 2 le).trans yd

#print axioms offset_bank
#print axioms dyadic_gcd
end
end Arxiv.«2211.10788».NormEuler
