import Green53AffineQuotientChannels
import Green53TrialFibreBounds

/-! # Two quotient evaluations on a shared input -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53MedianQuotientThreshold
open scoped Classical
local notation "F" => ZMod 2
variable {W : Type*} [Fintype W] [AddCommGroup W] [Module F W]

def shared_channel {l : ℕ} (f g : Fin l→W) : W×Cube l→ₗ[F] W×(offset f g).range :=
  (channel f).prod ((offset f g).rangeRestrict.comp (LinearMap.snd F W (Cube l)))

theorem shared_onto {l : ℕ} (f g : Fin l→W) : Function.Surjective (shared_channel f g) := by
  rintro ⟨x,h⟩
  obtain ⟨u,eqn⟩ := h.property
  refine ⟨(x-combine f u,u),Prod.ext ?_ (Subtype.ext eqn)⟩
  change x-combine f u+combine f u=x
  abel

theorem simultaneous_atom {l : ℕ} (f g : Fin l→W) (a : W) :
    mass (fun x => channel f x=a ∧ channel g x=a)=
      1/((Fintype.card W:ℝ)*(Fintype.card (offset f g).range:ℝ)) := by
  let h := shared_channel f g
  have ident (z : W×Cube l) : (channel f z=a ∧ channel g z=a) ↔ h z=(a,0) := by
    constructor
    · rintro ⟨hx,hy⟩
      refine Prod.ext hx (Subtype.ext ?_)
      change combine g z.2-combine f z.2=0
      exact sub_eq_zero.mpr (add_left_cancel (hy.trans hx.symm))
    · intro eqn
      have hx := congrArg Prod.fst eqn
      have hr := congrArg (fun w : W×(offset f g).range => w.2.val) eqn
      change combine g z.2-combine f z.2=0 at hr
      change channel f z=a at hx
      refine ⟨hx,?_⟩
      change z.1+combine g z.2=a
      rw [sub_eq_zero.mp hr]; exact hx
  rw [mass_ext ident,linear_pull h (shared_onto f g) (fun w => w=(a,0)),atom_mass,Fintype.card_prod,Nat.cast_mul]

theorem column_avoidance {l : ℕ} (f g : Fin l→W) (a : W) :
    mass (fun z => channel f z≠a ∧ channel g z≠a)=
      1-1/(Fintype.card W:ℝ)-1/(Fintype.card W:ℝ)+1/((Fintype.card W:ℝ)*(Fintype.card (offset f g).range:ℝ)) := by
  have first (b : Fin l→W) : mass (fun z => channel b z=a)=1/(Fintype.card W:ℝ) :=
    (linear_pull (channel b) (channel_onto b) (fun w => w=a)).trans (atom_mass a)
  calc
    _ = _ := avoid_two (fun z => channel f z=a) (fun z => channel g z=a)
    _ = _ := by rw [first,first,simultaneous_atom]

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.shared_channel
#print axioms Green53MedianQuotientThreshold.shared_onto
#print axioms Green53MedianQuotientThreshold.simultaneous_atom
#print axioms Green53MedianQuotientThreshold.column_avoidance
