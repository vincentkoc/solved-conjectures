import Erdos722ReachablePlanePartition

/-! # The parity obstruction to realizing two simple equations on one block -/
namespace Erdos722.EditRadius
open Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions IndexFourMotions PlaneSpectrum

/-- The character vanishes on every constant fibre field. -/
def EvenMask {I : Type*} [Fintype I] (m : I → Fibre) := ∀ w : Fibre,form m (fun _ => w)=0
instance {I : Type*} [Fintype I] (m : I → Fibre) : Decidable (EvenMask m) := by unfold EvenMask;infer_instance

def evenCode (a : CharCode) : Bool := ((a.val &&& 3) ^^^ ((a.val >>> 2) &&& 3) ^^^ (a.val >>> 4)) == 0

theorem even_code : ∀ a : CharCode,evenCode a=true ↔ EvenMask (unpack a) := by decide +kernel

/-- The order of the two row equations is arbitrary. -/
theorem local_parity : ∀ a b : CharCode,a≠0 → b≠0 → a≠b →
    simpleCode a=true → simpleCode b=true →
    (allowed a b≠0 ↔ simpleCode (third a b)=true ∨ evenCode a≠true ∨ evenCode b≠true) := by
  set_option maxRecDepth 40000 in
  set_option maxHeartbeats 16000000 in
  decide +kernel

def GoodFrame {I : Type*} [Fintype I] (m n : I → Fibre) :=
  Simple (m+n) ∨ ¬EvenMask m ∨ ¬EvenMask n

theorem local_simple_cut (a b : CharCode) (onto : Function.Surjective (matrix a b))
    (sa : Simple (unpack a)) (sb : Simple (unpack b)) :
    LocalCut (matrix a b) ↔ GoodFrame (unpack a) (unpack b) := by
  obtain ⟨na,nb,ne⟩ := (matrix_onto a b).mp onto
  rw [←allowed_iff,local_parity a b na nb ne ((simple_code a).mpr sa) ((simple_code b).mpr sb)]
  simp only [ne_eq,simple_code,even_code,third_word,GoodFrame]

theorem pull_even {d : ℕ} (B : Block d) (m : Word) : EvenMask (pullMask B m) ↔ EvenMask m := by
  have cn (w : Fibre) : restriction B (fun _ => w)=(fun _ => w) := by
    have l : liftScalar w (1 : Scalars d)=(fun _ => w) := funext (fun i => by change (1:ZMod 2) • w=w;exact one_smul _ _)
    rw [←l]
    funext j
    rw [restrict_scalar,show scalarRead B (1:Scalars d) j=1 from scalar_ones _]
    exact one_smul _ _
  unfold EvenMask
  simp only [form_pull,AddMonoidHom.comp_apply,cn]

theorem good_pull {d : ℕ} (B : Block d) (m n : Word) : GoodFrame (pullMask B m) (pullMask B n) ↔ GoodFrame m n := by
  simp only [GoodFrame,←pull_add,pull_simple,pull_even]

#print axioms local_simple_cut
#print axioms local_parity
#print axioms pull_even
end Erdos722.EditRadius
