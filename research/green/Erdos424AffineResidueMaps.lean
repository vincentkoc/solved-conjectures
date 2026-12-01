import Erdos424ResidueSixQuotient
import Erdos424CongruenceObstruction

/-! A path in the finite residue graph has one fixed positive slope and sends
every sufficiently large member of the original set into that target class. -/

namespace Erdos424AffineResidueMaps

open Erdos424 Erdos424HofstadterAffineSeeds Erdos424UnitCommutatorOrbits
open Erdos424ResidueSixQuotient Erdos424AdmissibleResidueGraph

def reachable (m : ℕ) (r q : ZMod m) : Prop :=
  ∃ a d N : ℕ, 0 < a ∧ (a : ZMod m)*r-d=q ∧
    ∀ x ≥ N, x ∈ generatedSet → d < a*x ∧ a*x-d ∈ generatedSet

theorem start (m : ℕ) (r : ZMod m) : reachable m r r := by
  refine ⟨1,0,1,by decide,by simp,?_⟩
  intro x hx hg
  simpa using And.intro (show 0 < x by omega) hg

theorem append {m : ℕ} (r : ZMod m) {k : ℕ} (hk : k ∈ generatedSet) :
    Set.MapsTo (affine (k : ZMod m)) (reachable m r) (reachable m r) := by
  rintro q ⟨a,d,N,ha,he,hw⟩
  have hk2 := (Erdos424CongruenceObstruction.generated hk).1
  refine ⟨k*a,k*d+1,N+d+k+2,Nat.mul_pos (by omega) ha,?_,?_⟩
  · rw [← he]
    push_cast
    unfold affine
    ring
  · intro x hx hg
    have hax : x ≤ a*x := by simpa using Nat.mul_le_mul_right x ha
    obtain ⟨hd,hm⟩ := hw x (by omega) hg
    have hbig : k < a*x-d := by omega
    have hr := join hk hm (ne_of_lt hbig)
    have ht : 1 < k*(a*x-d) := by
      apply lt_of_lt_of_le (show 1 < a*x-d by omega)
      simpa using Nat.mul_le_mul_right (a*x-d) (show 1 ≤ k by omega)
    rw [Nat.mul_sub,← Nat.mul_assoc] at hr ht
    exact ⟨by omega,by rwa [Nat.sub_add_eq]⟩

theorem all_classes (M : ℕ) (hM : 0 < M) {x y : ℕ} (hx : x%3 ≠ 1) (hy : y%3 ≠ 1) :
    reachable (6*M) x y := by
  let _ : NeZero (6*M) := ⟨by omega⟩
  obtain ⟨u,v,hu,hv,huv,cu,cv,g,u5,_⟩ := Erdos424LocalUnitPair.chosen M hM
  have fu := append (m := 6*M) (x : ZMod (6*M)) hu
  have fv := append (m := 6*M) (x : ZMod (6*M)) hv
  have hs := by_six (6*M) u v huv.le cu cv g fu fv
  exact saturate u5 fu (append _ two_mem) hs hx hy (start _ _)

end Erdos424AffineResidueMaps

#print axioms Erdos424AffineResidueMaps.reachable
#print axioms Erdos424AffineResidueMaps.start
#print axioms Erdos424AffineResidueMaps.append
#print axioms Erdos424AffineResidueMaps.all_classes
