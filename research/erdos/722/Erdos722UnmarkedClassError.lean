import Erdos722UnmarkedClassMass
import Erdos722VanishingSymmetricFraction

/-! # Relative error bounds for the asymmetric classes outside both marked families -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

theorem scale_error {q p W B T : ℕ} (pos : 0<p) (scale : q*p≤W) (bound : W*B≤p*T) :
    q*B≤T := by
  have chain : p*(q*B)≤p*T := calc
    _=q*p*B := by ac_rfl
    _≤W*B := Nat.mul_le_mul_right _ scale
    _≤p*T := bound
  exact Nat.le_of_mul_le_mul_left chain pos

/-- The count weights each class by the exact size of its orbit of fillings. -/
theorem unmarked_error {d k : ℕ} (hd : 3≤d)
    (s : 2^(k+1)*4^(2^d) ≤ 3^blockLoss d) (f : 2^(k+1)*2^d ≤ 64^pencilSize d) :
    let T := 55296^blockNumber (2^d)
    let mass := (unmarkedClasses d hd).card*4^(2^d)
    mass≤T ∧ 2^k*(T-mass)≤T := by
  let T := 55296^blockNumber (2^d)
  let E := symmetricFillings d hd
  let F := starredFillings d (pathArray d hd)
  let U := E∪F
  have bE := symmetric_count d hd
  have es : 2^(k+1)*E.card≤T := scale_error (by positivity : 0<4^(2^d)) s
    (bE.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have fs : 2^(k+1)*F.card≤T := scale_error (by positivity) f (any_star_count d _)
  have part : (unmarkedGood d hd).card+U.card=T := by
    change (univ\U).card+U.card=_
    rw [card_sdiff_of_subset (subset_univ _),Nat.sub_add_cancel (card_le_card (subset_univ _)),
      card_univ,← Nat.card_eq_fintype_card,full_card]
  have es' : 2*(2^k*E.card)≤T := by simpa only [pow_succ,mul_right_comm (2^k) 2,mul_comm (2^k*E.card)] using es
  have fs' : 2*(2^k*F.card)≤T := by simpa only [pow_succ,mul_right_comm (2^k) 2,mul_comm (2^k*F.card)] using fs
  change _≤T ∧ 2^k*(T-_)≤T
  rw [unmarked_class_mass]
  have diff : T-(unmarkedGood d hd).card=U.card := by omega
  rw [diff]
  refine ⟨by omega,?_⟩
  have le := Nat.mul_le_mul_left (2^k) (show U.card≤E.card+F.card from card_union_le ..)
  rw [Nat.mul_add] at le
  omega

private theorem power_scale {a b c : ℕ} (h : a+2*b≤c) : 2^a*4^b≤3^c := by
  calc
    _=2^(a+2*b) := by rw [pow_add,pow_mul];rfl
    _≤2^c := Nat.pow_le_pow_right (by decide) h
    _≤3^c := Nat.pow_le_pow_left (by decide) _

private theorem numeric_error {d k n b : ℕ} (hd : 3≤d) (hn : 2^d=n) (hb : blockNumber (2^d)=b)
    (s : 2^(k+1)*4^(2^d) ≤ 3^blockLoss d) (f : 2^(k+1)*2^d ≤ 64^pencilSize d) :
    let T := 55296^b
    let mass := (unmarkedClasses d hd).card*4^n
    mass≤T ∧ 2^k*(T-mass)≤T := by
  subst n b
  exact unmarked_error hd s f

/-- On 1,024 points the unmarked asymmetric classes alone attain a fraction
at least 1-2^{-64761} of the full free-orbit scale. -/
theorem thousand_twenty_four :
    let T := 55296^690880
    let mass := (unmarkedClasses 8 (by decide)).card*4^256
    mass≤T ∧ 2^64761*(T-mass)≤T := by
  have bb : blockNumber (2^8)=690880 := by decide +kernel
  have loss : blockLoss 8=605536 := by decide +kernel
  have pencil : pencilSize 8=10795 := by decide +kernel
  have s : 2^(64761+1)*4^(2^8)≤3^blockLoss 8 := by
    apply power_scale
    rw [loss]
    decide +kernel
  have f : 2^(64761+1)*2^8≤64^pencilSize 8 := by
    rw [pencil,show 64=2^6 by decide,← pow_mul,← pow_add]
  exact numeric_error (d:=8) (n:=256) (b:=690880) (k:=64761) (by decide) (by decide) bb s f

#print axioms scale_error
#print axioms unmarked_error
#print axioms thousand_twenty_four
end
end Erdos722.PathTransport
