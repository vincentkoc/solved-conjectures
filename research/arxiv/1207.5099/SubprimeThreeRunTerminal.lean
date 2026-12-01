import SubprimeThreeRunOriginalWord
import SubprimeTwoRunFinite

/-! Test the primitive pair forced by an integral row against the original recurrence. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

open TwoRun

def origin (L : ℕ) : ℕ × ℕ := if L=10 then (127,509) else (37,199)

def known (L : ℕ) (P : ℕ × ℕ) : Bool :=
  (L=10 || L=11) && (List.range L).any (fun k => decide ((step^[k]) (origin L) = P))

def candidate (m : Scaled) : ℕ × ℕ :=
  let y := m.den-m.a
  let g := m.b.gcd y
  (m.b/g,y/g)

def terminal (t : Template) (d : Divisors) : Bool :=
  let w := t.map (entry d)
  let m := scaled w
  let P := candidate m
  decide (0 < m.b ∧ P.1.Coprime P.2 ∧ 0 < P.1 ∧ m.b*P.2 = (m.den-m.a)*P.1 ∧
    (readWord P t.length ≠ w ∨ (step^[t.length]) P ≠ P ∨ known t.length P = true))

theorem terminal_sound {A : ℕ × ℕ} (hp : PositiveState A) (cop : A.1.Coprime A.2)
    {t : Template} {d : Divisors} (hword : readWord A t.length = t.map (entry d))
    (ret : (step^[t.length]) A = A) (ok : terminal t d = true) : known t.length A = true := by
  let w := t.map (entry d)
  let m := scaled w
  let P := candidate m
  obtain ⟨hb,hpp,hp₁,hrow,hex⟩ := of_decide_eq_true ok
  change 0 < m.b at hb
  change P.1.Coprime P.2 at hpp
  change 0 < P.1 at hp₁
  change m.b*P.2 = (m.den-m.a)*P.1 at hrow
  change readWord P t.length ≠ w ∨ (step^[t.length]) P ≠ P ∨ known t.length P = true at hex
  have h := original_matrix hp ret
  rw [hword] at h
  have hh := congrArg Prod.fst h
  change (m.a:ℚ)/m.den*A.1+(m.b:ℚ)/m.den*A.2=A.1 at hh
  have hd : (m.den:ℚ) ≠ 0 := by exact_mod_cast (scale_pos w).ne'
  field_simp [hd] at hh
  have e : m.a*A.1+m.b*A.2=m.den*A.1 := by
    exact_mod_cast (show (m.a:ℚ)*A.1+m.b*A.2=m.den*A.1 by linear_combination hh)
  have ra : (m.den-m.a)*A.1 = m.b*A.2 := by rw [Nat.sub_mul]; omega
  have cross : A.1*P.2=P.1*A.2 := by
    apply Nat.eq_of_mul_eq_mul_left hb
    calc m.b*(A.1*P.2) = A.1*(m.b*P.2) := by ring
         _ = P.1*((m.den-m.a)*A.1) := by rw [hrow]; ring
         _ = m.b*(P.1*A.2) := by rw [ra]; ring
  obtain ⟨hx,hy⟩ := coprime_ratio cop hpp hp₁ cross
  have eq : A=P := Prod.ext hx hy
  rw [← eq] at hex
  exact hex.resolve_left (not_not.mpr hword) |>.resolve_left (not_not.mpr ret)

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.terminal_sound
