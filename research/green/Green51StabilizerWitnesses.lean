import Green51StabilizerColors
import Green51FrameRows

/-! # Affine witnesses for the orbits of a point stabilizer -/

open Finset Green50Downsets Green51SystematicChecks Green51TwentyCodeModels
open Green51SiteStabilizer Green51FrameMaps Green51FrameRows Green51StabilizerColors
namespace Green51StabilizerWitnesses

def permCode (e : ℕ) (i : Point) : Point := Fin.ofNat 20 (digit 5 e i.val)
def raw (k : Fin 21) (i : Point) := (labels (extra k)).getD i.val 0
def motion (k : Fin 21) (e : ℕ) := matrix (labels (extra k)) e

/-- The first thirteen entries encode the affine map. All twenty entries name its action. -/
abbrev MapOK (k : Fin 21) (e : ℕ) :=
  imageOK (labels (extra k)) (labels (extra k)) (motion k e)=true ∧
  ∀ i : Point, raw k (permCode e i) = applyWord (motion k e).1 (motion k e).2 (raw k i)

theorem realizes {k : Fin 21} {e : ℕ} (valid : MapOK k e) :
    ∃ g : G k, ∀ i,g.val i=permCode e i := by
  obtain ⟨l,t,_,apply⟩ := certificate (labels (extra k)) _ (motion k e).1
    (motion k e).2 (of_decide_eq_true valid.1) (spanning _)
  have act (i : Point) : site k (permCode e i)=l (site k i)+t := by
    change point 12 (raw k (permCode e i))=l (point 12 (raw k i))+t
    rw [valid.2]
    exact (apply _).symm
  have inj : Function.Injective (permCode e) := by
    intro i j h
    exact injective_site k (l.injective (add_right_cancel
      ((act i).symm.trans ((congrArg (site k) h).trans (act j)))))
  let σ := Equiv.ofBijective _ ⟨inj,Finite.surjective_of_injective inj⟩
  exact ⟨⟨σ,l,t,act⟩,fun _ => rfl⟩

abbrev WitnessOK (k : Fin 21) (s : Finset Point) (x : Point) (w : Point × ℕ) :=
  MapOK k w.2 ∧ (∀ i∈s,permCode w.2 i=i) ∧ permCode w.2 x=w.1
end Green51StabilizerWitnesses
#print axioms Green51StabilizerWitnesses.realizes
