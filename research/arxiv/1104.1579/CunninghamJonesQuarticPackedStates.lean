import CunninghamJonesQuarticOrbitArithmetic

/-! Encode the four residues as one base-seven integer for kernel evaluation. -/
namespace CunninghamChain.JonesQuarticTest

def encode (s : Four (ZMod 7)) : ℕ :=
  s.1.val + 7*s.2.1.val + 49*s.2.2.1.val + 343*s.2.2.2.val

theorem digits (s : Four (ZMod 7)) :
    encode s%7=s.1.val ∧ encode s/7%7=s.2.1.val ∧
    encode s/49%7=s.2.2.1.val ∧ encode s/343=s.2.2.2.val := by
  have a:=s.1.val_lt
  have b:=s.2.1.val_lt
  have c:=s.2.2.1.val_lt
  have d:=s.2.2.2.val_lt
  unfold encode
  omega

theorem encode_zero (s : Four (ZMod 7)) (h : encode s=0) : s=(0,0,0,0) := by
  obtain ⟨a,b,c,d⟩:=s
  simp [encode] at h
  exact Prod.ext h.1.1.1 (Prod.ext h.1.1.2 (Prod.ext h.1.2 h.2))

def advance (a b c d s : ℕ) : ℕ :=
  let w:=s/343
  (a*w)%7 + 7*((1+s%7+b*w)%7) + 49*((s/7%7+c*w)%7) + 343*((s/49%7+d*w)%7)

theorem encode_step (a b c d : ZMod 7) (s : Four (ZMod 7)) :
    encode (step a b c d s) = advance a.val b.val c.val d.val (encode s) := by
  obtain ⟨p0,p1,p2,p3⟩:=digits s
  simp only [advance,p0,p1,p2,p3]
  simp only [step,encode,ZMod.val_add,ZMod.val_mul,show (1:ZMod 7).val=1 by decide,
    Nat.add_mod_mod,Nat.mod_add_mod]

def integerWalk (bank : Congruences) (a b c d T : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,s => s == 0
  | k+1,j,s =>
    ((s != 6 && s != 5 && s != 1) || covered bank T j) &&
    integerWalk bank a b c d T k (j+1) (advance a b c d s)

theorem integer_walk_sound (bank : Congruences) (a b c d : ZMod 7) (T k j : ℕ) (s : Four (ZMod 7))
    (ok : integerWalk bank a.val b.val c.val d.val T k j (encode s)=true) :
    walk bank a b c d T k j s=true := by
  induction k generalizing j s with
  | zero => simpa only [walk,decide_eq_true_eq] using encode_zero s (beq_iff_eq.mp ok)
  | succ k ih =>
    simp only [integerWalk,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at ok
    simp only [walk,Bool.and_eq_true,Bool.or_eq_true]
    refine ⟨?_, ih _ _ (by rw [encode_step];exact ok.2)⟩
    rcases ok.1 with h|cov
    · left
      apply decide_eq_true
      refine ⟨?_,?_,?_⟩
      · rintro rfl;exact h.1.1 (by decide)
      · rintro rfl;exact h.1.2 (by decide)
      · rintro rfl;exact h.2 (by decide)
    · exact Or.inr cov

#print axioms integer_walk_sound
end CunninghamChain.JonesQuarticTest
