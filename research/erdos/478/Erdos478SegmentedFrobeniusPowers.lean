import Erdos478PolynomialRootPeriodTest
import Lean.Elab.Tactic

/-! Short checks of successive binary-power segments can share intermediate
coefficient vectors without normalizing the entire exponent in one kernel call. -/
namespace Erdos478.FrobeniusCertificates

def continueBits (q : ℕ) (rule v seed : List ℕ) : List Bool → List ℕ
  | [] => seed
  | b::bs =>
    let a := continueBits q rule v seed bs
    let s := residuesMul q rule a a
    if b then residuesMul q rule v s else s

theorem powerBits_append (q : ℕ) (rule v : List ℕ) (low high : List Bool) :
    powerBits q rule v (low++high) = continueBits q rule v (powerBits q rule v high) low := by
  induction low with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append,powerBits,continueBits,ih]

theorem power_segment {q : ℕ} {rule v before after : List ℕ} (low high : List Bool)
    (prior : powerBits q rule v high=before) (step : continueBits q rule v before low=after) :
    powerBits q rule v (low++high)=after := by
  rw [powerBits_append,prior,step]

open Lean Elab Tactic in
/-- Compute candidate intermediate vectors in blocks of eight exponent bits.
Each proposed vector is checked by kernel reduction before it can be used
as the input to the next block. -/
elab "check_gap_power " qStx:num dStx:num "[" entries:num,* "]" : tactic => do
  let q := qStx.getNat
  let d := dStx.getNat
  let coeffs := entries.getElems.toList.map (·.getNat)
  let rule := ruleCoeffs q coeffs
  let start := variableVector coeffs.length
  let bits := (q^d).bits.reverse
  let qTerm : TSyntax `term := quote q
  let literals : Array (TSyntax `term) := coeffs.toArray.map (fun n ↦ quote n)
  let u : TSyntax `term ← `([$literals,*])
  let r : TSyntax `term ← `(ruleCoeffs $qTerm $u)
  let x : TSyntax `term ← `(variableVector (List.length $u))
  let mut prev := mkIdent (← mkFreshUserName `powerSegment)
  let mut hi : TSyntax `term ← `(([] : List Bool))
  let mut value := residueOne coeffs.length
  let mut exp := 0
  evalTactic (← `(tactic| have $prev : powerBits $qTerm $r $x [] = residueOne (List.length $r) := rfl))
  for i in [:(bits.length+7)/8] do
    let block := (bits.drop (i*8)).take 8
    value := continueBits q rule start value block.reverse
    exp := block.foldl (fun n b ↦ 2*n+(if b then 1 else 0)) exp
    let nm := mkIdent (← mkFreshUserName `powerSegment)
    let bs : Array (TSyntax `term) := block.reverse.toArray.map (fun b ↦ quote b)
    let cs : Array (TSyntax `term) := value.toArray.map (fun n ↦ quote n)
    let current : TSyntax `term ← `(($(quote exp) : ℕ).bits)
    evalTactic (← `(tactic| have $nm : powerBits $qTerm $r $x $current = [$cs,*] :=
      power_segment [$bs,*] $hi $prev (by decide +kernel)))
    hi := current
    prev := nm
  evalTactic (← `(tactic| change reduced (powerBits $qTerm $r $x $hi) = reduced [0,1]))
  evalTactic (← `(tactic| exact (congrArg reduced $prev).trans (by decide +kernel)))

#print axioms powerBits_append
#print axioms power_segment
end Erdos478.FrobeniusCertificates
