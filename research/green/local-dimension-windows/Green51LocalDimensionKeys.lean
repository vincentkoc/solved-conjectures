import Green51CommonScaleDimensions

/-! # Nearby exceptional dimensions admit only a short interval of integer denominators -/

open scoped Pointwise

open Finset
namespace Green51CorrectionDistribution

def keys (X W Q R : ℕ) :=
  (Icc 1 (4*Q/X)).filter (fun (k : ℕ) => X≤ Q/k+R ∧ Q/k≤ X+W+R)

theorem key_spread {X W Q R a b : ℕ} (big : 2*R≤ X) (xp : 0< X)
    (ha : a∈keys X W Q R) (hb : b∈keys X W Q R) (ab : a≤ b) :
    X^2*(b-a)≤ 8*Q*(W+2*R+1) := by
  obtain ⟨ai,_,ah⟩ := mem_filter.mp ha
  obtain ⟨bi,bl,_⟩ := mem_filter.mp hb
  have ap := (mem_Icc.mp ai).1
  have bp := (mem_Icc.mp bi).1
  have aX := (Nat.le_div_iff_mul_le xp).mp (mem_Icc.mp ai).2
  let G := X-R
  let L := W+2*R+1
  have cut : G≤ Q/b := by dsimp [G];omega
  have bot : G*b≤ Q := (Nat.le_div_iff_mul_le (by omega)).1 cut
  have top : Q< (G+L)*a := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).1
    dsimp [G,L]
    omega
  have diff : b=a+(b-a) := by omega
  have gr : G*(b-a)≤ L*a := by
    have z := bot.trans_lt top
    rw [diff] at z
    nlinarith only [z]
  have hyp : X≤ 2*G := by dsimp [G];omega
  have h1 := Nat.mul_le_mul_right (b-a) hyp
  have h2 : X*(b-a)≤ 2*(L*a) := by nlinarith only [h1,gr]
  have h3 := Nat.mul_le_mul_left X h2
  have h4 := Nat.mul_le_mul_left (2*L) aX
  change _≤ 8*Q*L
  nlinarith only [h3,h4]

theorem key_count {X W Q R : ℕ} (big : 2*R≤ X) (xp : 0< X) :
    X^2*(keys X W Q R).card≤ X^2+8*Q*(W+2*R+1) := by
  let J := keys X W Q R
  by_cases ne : J.Nonempty
  · let a := J.min' ne
    let b := J.max' ne
    have lower := J.min'_mem ne
    have upper := J.max'_mem ne
    have ab : a≤ b := J.min'_le _ upper
    have w := key_spread big xp lower upper ab
    have sub : J⊆Icc a b := fun x hx => mem_Icc.mpr ⟨J.min'_le x hx,J.le_max' x hx⟩
    have c := card_le_card sub
    rw [Nat.card_Icc] at c
    have cut : J.card≤ (b-a)+1 := by omega
    have h := Nat.mul_le_mul_left (X^2) cut
    change X^2*J.card≤_
    nlinarith only [h,w]
  · have clear : J=∅ := not_nonempty_iff_eq_empty.mp ne
    change X^2*J.card≤_
    simp [clear]

end Green51CorrectionDistribution

#print axioms Green51CorrectionDistribution.keys
#print axioms Green51CorrectionDistribution.key_spread
#print axioms Green51CorrectionDistribution.key_count
