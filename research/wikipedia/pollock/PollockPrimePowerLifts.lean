import PollockPrimeSeconds

/-! Lifting with a prescribed second coordinate through all prime powers. -/
namespace PollocksConjecture.LocalPairs

theorem lift_integer (p : ℕ) [Fact p.Prime] (t y x₀ : ℤ)
    (root : (scaled x₀+scaled y-t : ZMod p)=0)
    (smooth : slope (x₀ : ZMod p)≠0) (k : ℕ) :
    ∃ x : ℤ, (p:ℤ)^(k+1) ∣ scaled x+scaled y-t ∧ (x : ZMod p)=(x₀ : ZMod p) := by
  induction k with
  | zero =>
    refine ⟨x₀,?_,rfl⟩
    rw [zero_add,pow_one,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [scaled] using root
  | succ k ih =>
    obtain ⟨x,⟨b,eq⟩,red⟩ := ih
    let P : ℤ := (p:ℤ)^(k+1)
    change scaled x+scaled y-t=P*b at eq
    let r : ZMod p := -(b : ZMod p)/slope (x:ZMod p)
    let d : ℤ := r.val
    have dr : (d : ZMod p)=r := by simp [d]
    have reg : slope (x:ZMod p)≠0 := red.symm ▸ smooth
    have vanish : ((b+d*slope x : ℤ) : ZMod p)=0 := by
      push_cast
      change (b : ZMod p)+(d : ZMod p)*((slope x : ℤ) : ZMod p)=0
      rw [dr]
      have mapSlope : ((slope x : ℤ) : ZMod p)=slope (x : ZMod p) := by simp [slope]
      rw [mapSlope]
      simp [r,div_mul_cancel₀ _ reg]
    obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp vanish
    have pz : (P : ZMod p)=0 := by simp [P]
    refine ⟨x+P*d,?_,by simp [pz,red]⟩
    refine ⟨c+(p:ℤ)^k*(108*x*d^2+36*P*d^3),?_⟩
    have expansion : scaled (x+P*d)+scaled y-t=
        (scaled x+scaled y-t)+P*d*slope x+P^2*(108*x*d^2+36*P*d^3) := by
      unfold scaled slope
      ring
    rw [expansion,eq]
    rw [pow_succ (p:ℤ) (k+1)]
    change _=P*p*(c+(p:ℤ)^k*(108*x*d^2+36*P*d^3))
    have P_eq : P=(p:ℤ)^k*p := pow_succ _ _
    linear_combination P*hc + P*(108*x*d^2+36*P*d^3)*P_eq

#print axioms PollocksConjecture.LocalPairs.lift_integer

end PollocksConjecture.LocalPairs
