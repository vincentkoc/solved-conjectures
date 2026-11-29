import CunninghamJonesEndpointSearch

/-! Kernel certificates for reflected polynomial factors with large integral coefficients. -/
namespace CunninghamChain.JonesEndpointSearch
open Lean Meta Elab Tactic

private def branches (p : Parameters) (xs : List State) : Prop :=
  xs.foldr (fun s tail => Excluded p s ∧ tail) True

private theorem branch_of_decide (p : Parameters) (s : State) (xs : List State)
    (ht : terminal p s = false) (hx : decide (children p s = xs) = true)
    (hs : branches p xs) : Excluded p s := by
  refine .step ht ?_
  rw [of_decide_eq_true hx]
  clear hx ht
  induction xs with
  | nil => simp
  | cons s ss ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact hs.1
    · exact ih hs.2 c hc

private def addClosedProof (type proof : Expr) : MetaM Expr := do
  let name ← mkAuxLemma [] type proof (kind? := `_jonesReflection)
  return mkConst name

private def nodeCount (p : Parameters) : Nat → State → Nat
  | 0, _ => 1
  | depth+1, s => 1 + ((children p s).map (nodeCount p depth)).sum

/-- For each branching certificate the kernel checks the literal child list by decidable
equality. This avoids unfolding integer expressions to compare long lists by reflexivity. -/
partial def checkedReflection (p : Parameters) (parameter : Name)
    (fuel : Nat) (s : State) : MetaM Expr := do
  let pe := mkConst parameter
  let se := toExpr s
  let goal := mkApp2 (mkConst ``Excluded) pe se
  let yes ← mkEqRefl (mkConst ``Bool.true)
  if nodeCount p fuel s ≤ 96 then
    let proof := mkApp4 (mkConst ``excluded_of_check) pe (mkNatLit fuel) se yes
    return ← addClosedProof goal proof
  let xs := children p s
  let mut hs := mkConst ``True.intro
  for child in xs.reverse do
    let childProof ← checkedReflection p parameter (fuel-1) child
    hs ← mkAppM ``And.intro #[childProof,hs]
  let proof := mkApp6 (mkConst ``branch_of_decide) pe se (toExpr xs)
    (← mkEqRefl (mkConst ``Bool.false)) yes hs
  addClosedProof goal proof

#print axioms branch_of_decide
end CunninghamChain.JonesEndpointSearch
