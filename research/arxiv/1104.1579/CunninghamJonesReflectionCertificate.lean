import CunninghamJonesEndpointSearch

/-! Split large reflected-factor trees into separately kernel-checked
subtrees. A natural-number fuel cutoff can certify only a closed branch. -/
namespace CunninghamChain.JonesEndpointSearch
open Lean Meta Elab Tactic

private def AllBranches (p : Parameters) : List State → Prop
  | [] => True
  | s :: ss => Excluded p s ∧ AllBranches p ss

private theorem branchProof (p : Parameters) (s : State) (next : List State)
    (ht : terminal p s = false) (hn : children p s = next)
    (hs : AllBranches p next) : Excluded p s := by
  refine .step ht ?_
  rw [hn]
  clear hn ht
  induction next with
  | nil => simp
  | cons t ts ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hs.1
    · exact ih hs.2 _ hx

private def subtreeSize (p : Parameters) : Nat → State → Nat
  | 0, _ => 1
  | n+1, s => 1 + ((children p s).map (subtreeSize p n)).sum

/-- The elaborator chooses where to split the search. Reduction of
`children`, `terminal`, and `check` still happens in kernel proof terms. -/
partial def reflectionCertificate (p : Parameters) (parameter : Name)
    (fuel : Nat) (s : State) : MetaM Expr := do
  let pe := mkConst parameter
  let se := toExpr s
  let goal := mkApp2 (mkConst ``Excluded) pe se
  if subtreeSize p fuel s ≤ 96 then
    let proof := mkApp4 (mkConst ``excluded_of_check) pe (mkNatLit fuel) se
      (← mkEqRefl (mkConst ``Bool.true))
    return ← mkAuxTheorem goal proof (kind? := `_jonesSubtree)
  let next := children p s
  let mut hs := mkConst ``True.intro
  for child in next.reverse do
    hs ← mkAppM ``And.intro #[← reflectionCertificate p parameter (fuel-1) child, hs]
  let ne := toExpr next
  let proof := mkApp6 (mkConst ``branchProof) pe se ne
    (← mkEqRefl (mkConst ``Bool.false)) (← mkEqRefl ne) hs
  return ← mkAuxTheorem goal proof (kind? := `_jonesBranch)

#print axioms excluded_of_check
end CunninghamChain.JonesEndpointSearch
