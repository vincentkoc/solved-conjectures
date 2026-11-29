import Green33SmallCayleyCodes

/-! Explicit vertex maps in the noncyclic groups. Each finite certificate
checks the connection hypotheses, injectivity, and adjacency in both directions. -/
namespace Green33SmallCayley
open Finset
open scoped Pointwise

private def fourMaps : Fin 3 → List ℕ := ![[0,1,3,2],
    [0,1,2,3],
    [0,2,1,3]]
private def twelveMaps : Fin 3 → List ℕ := ![[0,4,8,3,7,11,9,1,5,6,10,2],
    [0,4,8,3,7,11,6,10,2,9,1,5],
    [0,4,8,6,10,2,3,7,11,9,1,5]]

private def fourCode (i : Fin 3) (x : ZMod 2 × ZMod 2) : ZMod 4 :=
  ((fourMaps i).getD (2*x.1.val+x.2.val) 0 : ℕ)
private def twelveCode (i : Fin 3) (x : (ZMod 2 × ZMod 2) × ZMod 3) : ZMod 12 :=
  ((twelveMaps i).getD (3*(2*x.1.1.val+x.1.2.val)+x.2.val) 0 : ℕ)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 3000000 in
theorem cyclic_four : ∀ S:Finset (ZMod 4),Valid S 2 → Code id S fourSet := by
  unfold Valid Code
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 3000000 in
theorem klein_four : ∀ S:Finset (ZMod 2 × ZMod 2),Valid S 2 →
    ∃ i:Fin 3,Code (fourCode i) S fourSet := by
  unfold Valid Code
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 3000000 in
theorem cyclic_five : ∀ S:Finset (ZMod 5),Valid S 2 →
    ∃ a:ZMod 5,Code (fun x=>a*x) S fiveSet := by
  unfold Valid Code
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
theorem cyclic_twelve : ∀ S:Finset (ZMod 12),Valid S 4 → S=twelveSet := by
  unfold Valid
  decide +kernel

private instance (S : Finset ((ZMod 2 × ZMod 2) × ZMod 3)) : Decidable (Valid S 4) := by
  unfold Valid
  infer_instance

set_option synthInstance.maxSize 8192 in
private instance (S : Finset ((ZMod 2 × ZMod 2) × ZMod 3)) (i : Fin 3) :
    Decidable (Code (twelveCode i) S twelveSet) := by
  unfold Code
  infer_instance

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
theorem noncyclic_twelve : ∀ S:Finset ((ZMod 2 × ZMod 2) × ZMod 3),Valid S 4 →
    ∃ i:Fin 3,Code (twelveCode i) S twelveSet := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
theorem cyclic_thirteen : ∀ S:Finset (ZMod 13),Valid S 4 →
    ∃ a:ZMod 13,Code (fun x=>a*x) S thirteenSet := by
  unfold Valid Code
  decide +kernel

#print axioms cyclic_four
#print axioms klein_four
#print axioms cyclic_five
#print axioms cyclic_twelve
#print axioms noncyclic_twelve
#print axioms cyclic_thirteen
end Green33SmallCayley
