import SubprimeThreeRunBlockScore

/-! Check a divisor subtree with the same integer score expressed by fixed block coefficients. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

def verifyScore (F : Divisors → ℤ) (ok : Divisors → Bool) : ℕ → List Slot → Divisors → ℕ → Bool
  | 0, u, d, _ => u.isEmpty && ok d
  | _+1, [], d, _ => ok d
  | fuel+1, j::js, d, k =>
    let u := j::js
    let f v := F (fill u d v)
    if 0 ≤ f 0 ∨ f (lowerDen k) < 0 then true else
      let B := candidateCutoff js.isEmpty f
      if 0 ≤ f (B+1) then false else
        if js.isEmpty then
          (B ≤ 1 || 0 < f (B-1)) && (f B != 0 || ok (fill u d B))
        else
          u.all fun i => (List.range B).all fun v =>
            if allowed (v+1) && decide (k ≤ key i (v+1)) then
              verifyScore F ok fuel (u.filter (· ≠ i)) (Function.update d i (v+1)) (key i (v+1))
            else true

theorem verify_equiv (t : Template) (ok : Divisors → Bool) (F : Divisors → ℤ)
    (hf : ∀ d, evalScore t d = F d) (fuel : ℕ) (u : List Slot) (seed : Divisors) (k : ℕ) :
    verify t ok fuel u seed k = verifyScore F ok fuel u seed k := by
  have e : F=evalScore t := (funext hf).symm
  subst F
  induction fuel generalizing u seed k with
  | zero => rfl
  | succ n ih =>
    cases u with
    | nil => rfl
    | cons i is => simp only [verify,verifyScore,ih]

def fastChild (a b c : ℕ) (A B C : Scaled) (e : Bool) (i : Slot) :=
  verifyScore (blockScore A B C e) (terminal (slots a b c)) 5
    ((List.finRange 6).filter (· ≠ i)) (Function.update (fun _ => 0) i 1) (key i 1)

theorem checked_block {a b c : ℕ} {A B C : Scaled} {e : Bool} {i : Slot}
    (ha : A=averages a) (hb : B=averages b) (hc : C=averages c)
    (he : e=decide ((a+b+c+6)%2=0)) (h : fastChild a b c A B C e i = true) :
    childTest (slots a b c) i = true := by
  subst A; subst B; subst C; subst e
  unfold childTest
  rw [verify_equiv _ _ _ (block_score a b c)]
  exact h

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.checked_block
