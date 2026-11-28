import Green51FrameRows
import Lean.Elab.Term

/-! # Producing a finite orbit traversal for the kernel checker -/

open Green51FrameRows Green51FrameMaps Green51ExtensionBits
namespace Green51FrameTraversal

/-- Each recorded edge goes from an already reached label to a new label.
Chunks hold at most 48 sixteen-bit edges. -/
private def search (a gs rs : List ℕ) : List (ℕ × ℕ) := Id.run do
  let maps := (gs.map (matrix a)).toArray
  let mut queue := rs.toArray
  let mut seen := bits rs
  let mut chunks : Array (ℕ × ℕ) := #[]
  let mut chunk := 0
  let mut size := 0
  for i in [:4096] do
    let some x := queue[i]? | break
    for j in [:maps.size] do
      let some (t,cols) := maps[j]? | continue
      let y := applyWord t cols x
      unless seen.testBit y do
        seen := mark seen y
        queue := queue.push y
        chunk := chunk ||| ((16*x+j) <<< (16*size))
        size := size+1
        if size=48 then
          chunks := chunks.push (size,chunk)
          chunk := 0
          size := 0
  if size>0 then chunks := chunks.push (size,chunk)
  return chunks.toList

open Lean Meta Elab Term in
private partial def naturals (e : Expr) : MetaM (List Nat) := do
  let v ← whnf e
  match_expr v with
  | List.nil _ => return []
  | List.cons _ a as => do
    let some n ← getNatValue? (←whnf a) | throwError "expected a numeral"
    return n :: (←naturals as)
  | _ => throwError "expected a closed list of natural numbers"

open Lean Meta Elab Term in
elab "frameTape% " a:term ", " gs:term ", " rs:term : term => do
  let nt := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  let read (stx : Syntax) := do naturals (←elabTermEnsuringType stx nt)
  return toExpr (search (←read a) (←read gs) (←read rs))

end Green51FrameTraversal

#print axioms Green51FrameRows.row
