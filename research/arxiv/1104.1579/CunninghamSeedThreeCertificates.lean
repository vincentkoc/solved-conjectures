import CunninghamBalancedEndpointVerifier

/-! Closed kernel certificates for the two endpoint searches at leading
coefficient three. -/
namespace CunninghamChain.EndpointSearch

private def Checked (k : ℤ) (j : ℕ) : List State → Prop
  | [] => True
  | x::xs => check k j x=true ∧ Checked k j xs

private theorem checked_node (k : ℤ) (j : ℕ) (s : State) (cs : List State)
    (term : terminal k s=false) (eq : children k s=cs) (sub : Checked k j cs) :
    check k (j+1) s=true := by
  suffices h : cs.all (check k j)=true by simp [check,term,eq,h]
  clear eq term
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨h,rest⟩ := sub
    simp [h,ih rest]

open Lean Meta in
/-- Every surviving branch at depth eleven has its own closed
kernel reduction. The parent proof combines those results. -/
private partial def certificate (k : ℤ) (j : Nat) (s : State) : MetaM Expr := do
  let ke := toExpr k
  let se := toExpr s
  let call := mkApp3 (mkConst ``check) ke (toExpr j) se
  let yes := mkConst ``Bool.true
  if matched k s || s.1.length ≥ 12 || j == 0 then
    return ← mkAuxTheorem (←mkEq call yes) (←mkEqRefl yes) (kind? := `_threeEndpointEnd)
  let next := children k s
  if terminal k s then throwError "unexpected terminal {repr s}"
  let je := toExpr (j-1)
  let cs := toExpr next
  let mut sub := mkConst ``True.intro
  for child in next.reverse do
    let childProof ← certificate k (j-1) child
    sub ← mkAppM ``And.intro #[childProof,sub]
  let proof := mkAppN (mkConst ``checked_node)
    #[ke,je,se,cs,←mkEqRefl (mkConst ``Bool.false),←mkEqRefl cs,sub]
  if s.1.length % 4 == 0 then
    mkAuxTheorem (←mkEq call yes) proof (kind? := `_balancedNode)
  else return proof


open Lean Elab Tactic in
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem minus_three_checked : check 3 34 (initial 3)=true := by
  run_tac liftMetaTactic fun g => do
    g.assign (←certificate 3 34 (initial 3))
    return []

open Lean Elab Tactic in
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem plus_three_checked : check (-3) 85 (initial (-3))=true := by
  run_tac liftMetaTactic fun g => do
    g.assign (←certificate (-3) 85 (initial (-3)))
    return []

#print axioms minus_three_checked
#print axioms plus_three_checked

end CunninghamChain.EndpointSearch
