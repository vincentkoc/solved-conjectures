import CunninghamJonesQuarticCertifiedCases
import CunninghamJonesQuarticOrbitDigit1
import CunninghamJonesQuarticOrbitDigit2
import CunninghamJonesQuarticOrbitDigit3
import CunninghamJonesQuarticOrbitDigit4
import CunninghamJonesQuarticOrbitDigit5
import CunninghamJonesQuarticOrbitDigit6

/-! Every degree passing the checked residue test gives a whole degree slice of Jones's conjecture. -/
namespace CunninghamChain.JonesQuarticTest
open JonesDegreeTests Polynomial

theorem all_orbits (a b c d : ZMod 7) (nz : a ≠ 0) : orbitPass a b c d = true := by
  have cases : ∀ x : ZMod 7, x ≠ 0 → x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by decide
  rcases cases a nz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit_digit_1 b c d
  · exact orbit_digit_2 b c d
  · exact orbit_digit_3 b c d
  · exact orbit_digit_4 b c d
  · exact orbit_digit_5 b c d
  · exact orbit_digit_6 b c d

theorem clear_of_admissible {n : ℕ} (good : admissible residueBank n=true) : clearAt n := by
  intro a b c d nz
  have cert:=all_orbits a b c d nz
  simp only [orbitPass,Bool.and_eq_true,decide_eq_true_eq] at cert
  apply orbit_excludes cert.1 _ good
  exact integer_walk_sound _ a b c d _ _ 0 (0,0,0,0) cert.2

theorem accepted_degree {q t : ℕ} (prime : q.Prime) (oddq : Odd q)
    (ord : orderOf (2:ZMod q)=q-1) (odd : Odd t)
    (good : admissible residueBank ((4*q)%957600)=true) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) (4*q)).map (Int.castRingHom ℚ)) :=
  degree_slice prime oddq ord odd (clear_of_admissible good)

theorem certified_degrees {q t : ℕ} (member : q ∈ examplePrimeParts) (odd : Odd t) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) (4*q)).map (Int.castRingHom ℚ)) := by
  have row:=List.all_eq_true.mp examples_valid.2.2 q member
  simp only [Bool.and_eq_true,decide_eq_true_eq] at row
  obtain ⟨prime,qo,order⟩:=orderTest_sound row.1.1
  exact accepted_degree prime qo order odd row.2

theorem paper_degree_cases {q : ℕ} (member : q ∈ examplePrimeParts) (k : ℕ) :
    let t:=2*((k+2)/2)+1
    Irreducible ((jonesSumPolynomial (jonesConstant t) (4*q)).map (Int.castRingHom ℚ)) ↔ 4*q≠t := by
  dsimp only
  exact ⟨fun _=>by omega,fun _=>certified_degrees member ⟨_,rfl⟩⟩

#print axioms accepted_degree
#print axioms paper_degree_cases
end CunninghamChain.JonesQuarticTest
