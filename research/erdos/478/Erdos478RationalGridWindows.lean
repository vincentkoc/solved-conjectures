import Erdos478AnchoredPairInjection

/-! An exact geometric description of the allowable starts, including both ends of the canonical domain. -/
namespace Erdos478.AnchoredMass
noncomputable section

theorem anchor_iff_grid (p a H T Q : ℕ) : HasAnchor p a H T Q ↔
    ∃ b : ℕ,0<b ∧ b≤Q ∧ b*H≤T ∧ ∃ m : ℤ,
      m*p-2*(T:ℤ)≤(b:ℤ)*a ∧ (b:ℤ)*(a+H:ℕ)≤m*p+2*(T:ℤ) := by
  constructor
  · rintro ⟨b,hb,cap,cost,u,box,eq⟩
    have congr : (u:ZMod p)=(((b:ℤ)*a:ℤ):ZMod p) := by push_cast;exact eq
    obtain ⟨m,hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub u ((b:ℤ)*a) p).mp congr
    refine ⟨b,hb,cap,cost,m,?_,?_⟩
    · linarith only [hm,box.1]
    · push_cast;linarith only [hm,box.2]
  · rintro ⟨b,hb,cap,cost,m,lo,hi⟩
    let u := (b:ℤ)*a-m*p
    have eq : (u:ZMod p)=(((b:ℤ)*a:ℤ):ZMod p) := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub u ((b:ℤ)*a) p).mpr
      exact ⟨m,by dsimp only [u];ring⟩
    refine ⟨b,hb,cap,cost,u,⟨?_,?_⟩,by simpa only [Int.cast_mul,Int.cast_natCast] using eq⟩
    · dsimp only [u];linarith only [lo]
    · push_cast at hi;dsimp only [u];linarith only [hi]

theorem endpoint_anchor {p a H T : ℕ} (ep : a+H<p) (budget : H≤T)
    (ends : a+H≤2*T ∨ p≤a+2*T) : HasAnchor p a H T 1 := by
  apply (anchor_iff_grid ..).mpr
  refine ⟨1,by decide,le_rfl,by simpa only [one_mul] using budget,?_⟩
  rcases ends with front|back
  · refine ⟨0,?_,?_⟩ <;> push_cast <;> omega
  · refine ⟨1,?_,?_⟩ <;> push_cast <;> omega

#print axioms anchor_iff_grid
#print axioms endpoint_anchor
end
end Erdos478.AnchoredMass
