import Green51HammingCenterMass
import Green51HammingBallCosets
import Green51RoundedAddressInputs

/-! # Size and absent directions of a strict middle Hamming ball -/

open scoped Pointwise

open Finset Green50Downsets Green51TopLayers Green51PopularLayers Green53ParityThreshold
open scoped Classical Pointwise
namespace Green51MixedHamming

theorem middle_mass {m r : ℕ} (shape : m=2*r+2) :
    2*(Green50Sharp.ball m r).card+m.choose (m/2)=2^m := by
  have h := Green51HammingCapacity.middle_identity (n:=m) (r:=r) (d:=1) (by omega)
  rw [show m-r=(r+1)+1 by omega, show Ico (r+1) (r+1+1)={r+1} by ext i; simp, sum_singleton] at h
  simpa only [show m/2=r+1 by omega] using h

theorem middle_absent {m r : ℕ} (shape : m=2*r+2) (v : Cube m) (small : (zeros v).card≤1) :
    (representatives (Green50Sharp.ball m r) v).card=0 := by
  have top : v∈topLayers m 1 := mem_filter.mpr ⟨mem_univ _,small⟩
  rw [←missing_ball (r:=r) (by omega : m=2*r+1+1)] at top
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  apply (mem_compl.mp top)
  exact mem_add.mpr ⟨v+x,b,x,a,by ext i; simp [Pi.add_apply,add_assoc,show ∀ u : F, u+u=0 from by decide]⟩

end Green51MixedHamming

#print axioms Green51MixedHamming.middle_mass
#print axioms Green51MixedHamming.middle_absent
