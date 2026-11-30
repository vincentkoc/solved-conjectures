import EmirpOrientationOscillation
import EmirpReversedPrefixUnits

/-! Each emirp pair contributes its larger member to the smaller-reversal orientation. -/
namespace Emirp.Orientation

private theorem full_flip {n k : ℕ} (lo : 10^k≤n) (hi : n<10^(k+1)) :
    reverse10 n=flip (k+1) n := by
  have h := reverse_prefix (j:=k+1) (h:=0) (by simpa only [Nat.add_zero] using block_length lo hi)
  simpa only [pow_zero,Nat.div_one,Nat.mod_eq_of_lt hi] using h

theorem prime_reverse_involution {p : ℕ} (prime : p.Prime) : reverse10 (reverse10 p)=p := by
  let k := Nat.log 10 p
  have lo : 10^k≤p := Nat.pow_log_le_self 10 prime.ne_zero
  have hi : p<10^(k+1) := Nat.lt_pow_succ_log_self (by decide) p
  have nz : p%10≠0 := by
    intro h
    have dv := Nat.dvd_of_mod_eq_zero h
    have e := (Nat.dvd_prime prime).mp dv |>.resolve_left (by decide)
    rw [← e] at prime
    exact (by decide : ¬Nat.Prime 10) prime
  have rev := full_flip lo hi
  have high : reverse10 p<10^(k+1) := rev ▸ flip_bound hi
  have low : 10^k≤reverse10 p := by
    have lead := reverse_leading lo hi
    have pos : 1≤reverse10 p/10^k := by omega
    simpa only [one_mul] using (Nat.le_div_iff_mul_le (by positivity : 0<10^k)).mp pos
  rw [full_flip low high,rev,flip_flip hi]

theorem original_oriented_question : (type_of% @Emirp.infinitude_question) ↔
    {p : ℕ | p.Prime ∧ (reverse10 p).Prime ∧ smaller p}.Infinite := by
  let D := {p : ℕ | p.Prime ∧ (reverse10 p).Prime ∧ smaller p}
  have sub : D ⊆ {p : ℕ | IsEmirp p} := fun p h => ⟨h.1,h.2.1,h.2.2.ne⟩
  have cover : {p : ℕ | IsEmirp p} ⊆ D ∪ reverse10 '' D := by
    intro p hp
    obtain ⟨prime,rprime,ne⟩ := hp
    rcases lt_or_gt_of_ne ne with lo|hi
    · exact Or.inl ⟨prime,rprime,lo⟩
    · have inv := prime_reverse_involution prime
      have again : (reverse10 (reverse10 p)).Prime := by rw [inv]; exact prime
      have descending : smaller (reverse10 p) := by change reverse10 (reverse10 p)<reverse10 p; rw [inv]; exact hi
      exact Or.inr ⟨reverse10 p,⟨rprime,again,descending⟩,inv⟩
  change {p : ℕ | IsEmirp p}.Infinite ↔ D.Infinite
  constructor
  · intro inf fin
    exact inf ((fin.union (fin.image reverse10)).subset cover)
  · intro inf
    exact inf.mono sub

#print axioms Emirp.Orientation.prime_reverse_involution
#print axioms Emirp.Orientation.original_oriented_question

end Emirp.Orientation
