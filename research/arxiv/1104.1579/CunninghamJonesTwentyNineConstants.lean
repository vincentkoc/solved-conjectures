import CunninghamJonesCompositeReflectionCriterion

/-! At Jones's parameter 29 all nontrivial factor pairs require a constant two. -/
namespace CunninghamChain.JonesCompositeReflection

theorem force_two_twenty_nine (u v j : ℕ) (hu : 1<u) (small : u≤v)
    (prod : u*v=jonesConstant 29) (hs : (u:ZMod (jonesConstant 29-1))^(j+1)=1)
    (hc : ((u:ZMod v)^2)^j=1) : u=2 := by
  change u*v=357913942 at prod
  change (u:ZMod 357913941)^(j+1)=1 at hs
  have prime : Nat.Prime 3033169 := by norm_num
  have dv : 3033169 ∣ u*v := prod ▸ (by decide)
  have less : u<3033169 := by nlinarith [Nat.mul_le_mul_left u small]
  have pv : 3033169 ∣ v := (prime.dvd_mul.mp dv).resolve_left (Nat.not_dvd_of_pos_of_lt (by omega) less)
  obtain ⟨w,hw⟩ := pv
  have fac : u*w=118 := by rw [hw] at prod;nlinarith only [prod]
  have bound := Nat.le_of_dvd (by decide : 0<118) (show u∣118 from ⟨w,fac.symm⟩)
  have table : ∀ a : Fin 119, 1<a.val → a.val∣118 → a.val=2 ∨ a.val=59 ∨ a.val=118 := by decide
  rcases table ⟨u,by omega⟩ hu ⟨w,fac.symm⟩ with r|r|r
  · exact r
  · change u=59 at r
    subst u
    have val : v=6066338 := by omega
    rw [val] at hc
    exact (exclude_by_parity (m:=357913942) (p:=7) (k:=3) (l:=758292)
      (by decide) (by decide) (by decide) (by decide +kernel) (by
        have h : (59:ℕ)^1516584 % 6066338 = 6066337 :=
          by run_tac Lean.Elab.Tactic.liftMetaTactic fun g => do
               let ⟨_,pf⟩ := Mathlib.Meta.NormNum.evalNatPowMod
                 (Lean.mkRawNatLit 59) (Lean.mkRawNatLit 1516584) (Lean.mkRawNatLit 6066338)
               g.assign pf
               return []
        have hh := (ZMod.natCast_eq_natCast_iff (59^1516584) 6066337 6066338).mpr h
        rw [Nat.cast_pow] at hh
        rw [←pow_mul,show 2*758292=1516584 by decide,hh]
        decide) hs hc).elim
  · change u=118 at r
    subst u
    have val : v=3033169 := by omega
    rw [val] at hc
    exact (exclude_by_parity (m:=357913942) (p:=7) (k:=3) (l:=758292)
      (by decide) (by decide) (by decide) (by decide +kernel) (by
        have h : (118:ℕ)^1516584 % 3033169 = 3033168 :=
          by run_tac Lean.Elab.Tactic.liftMetaTactic fun g => do
               let ⟨_,pf⟩ := Mathlib.Meta.NormNum.evalNatPowMod
                 (Lean.mkRawNatLit 118) (Lean.mkRawNatLit 1516584) (Lean.mkRawNatLit 3033169)
               g.assign pf
               return []
        have hh := (ZMod.natCast_eq_natCast_iff (118^1516584) 3033168 3033169).mpr h
        rw [Nat.cast_pow] at hh
        rw [←pow_mul,show 2*758292=1516584 by decide,hh]
        decide) hs hc).elim

#print axioms force_two_twenty_nine
end CunninghamChain.JonesCompositeReflection
