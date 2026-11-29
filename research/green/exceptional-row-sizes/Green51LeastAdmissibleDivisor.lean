import Green51ExceptionalCardinalities

/-! # The least admissible factor of a large exceptional size is prime -/

open scoped Pointwise

namespace Green51RootSizeSieve

open Green51PossibleRootFibres

def cutoff : ℕ := 40*81^2

theorem small_factor_allowed {k : ℕ} (big : cutoff<k) (exc : Exceptional k) {a : ℕ}
    (divides : a∣k) (allow : Allowed a) : 81<a := by
  have bound := obstruct_factor exc divides allow
  by_contra! h
  have sq := Nat.mul_self_le_mul_self h
  unfold cutoff at big
  nlinarith

theorem least_prime {k t : ℕ} (big : cutoff<k) (exc : Exceptional k) (tk : t∣k) (at' : Allowed t) :
    ∃ p, p.Prime ∧ 81<p ∧ p∣t ∧ ∀ a, a∣t → Allowed a → p≤a := by
  classical
  have nonempty : ∃ a, a∣t ∧ Allowed a := ⟨t,dvd_rfl,at'⟩
  let p := Nat.find nonempty
  obtain ⟨pt,ap⟩ := Nat.find_spec nonempty
  have minimal (a : ℕ) (at' : a∣t) (al : Allowed a) : p≤a := Nat.find_min' nonempty ⟨at',al⟩
  have lp : 81<p := small_factor_allowed big exc (pt.trans tk) ap
  refine ⟨p,?_,lp,pt,minimal⟩
  by_contra np
  obtain ⟨a,ad,aa,less⟩ := Nat.exists_dvd_of_not_prime2 (show 2≤p by omega) np
  obtain ⟨b,ab⟩ := ad
  have apos : 0<a := by omega
  have bpos : 0<b := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at ab; omega)
  have bl : b<p := by rw [ab]; nlinarith
  have lowA : a<10 := by
    by_contra! h
    exact (Nat.not_le_of_gt less) (minimal a (dvd_trans ⟨b,ab⟩ pt) (Or.inr (Or.inr h)))
  have lowB : b<10 := by
    by_contra! h
    exact (Nat.not_le_of_gt bl) (minimal b (dvd_trans ⟨a,ab.trans (mul_comm ..)⟩ pt) (Or.inr (Or.inr h)))
  have upper := Nat.mul_le_mul (show a≤9 by omega) (show b≤9 by omega)
  omega

end Green51RootSizeSieve

#print axioms Green51RootSizeSieve.cutoff
#print axioms Green51RootSizeSieve.small_factor_allowed
#print axioms Green51RootSizeSieve.least_prime
