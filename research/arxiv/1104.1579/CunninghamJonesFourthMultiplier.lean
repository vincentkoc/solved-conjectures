import CunninghamJonesFourthCyclicWitness
import CunninghamJonesCyclicOrbitPeriods

/-! An arithmetic obstruction on the degree plus one in Jones's fourth parameter. -/
namespace CunninghamChain.CyclicJones

def periodBound : ℕ := (Finset.Icc 1 402).lcm id

theorem common_multiplier_period {j : ℕ} (hj : 0<j) (cls : 30∣j+1)
    (red : ¬Irreducible ((jonesSumPolynomial 342 j).map (Int.castRingHom ℚ)))
    (c₁ : Nat.Coprime 11 (j+1)) (c₂ : Nat.Coprime 31 (j+1))
    {t : ZMod (j+1)} {i k : ℕ} (hi : t=11^i) (hk : t=31^k) :
    ∃ u v : ℕ, 0<u ∧ 0<v ∧ u≤402 ∧ v≤358 ∧ t^(u.lcm v)=1 := by
  obtain ⟨h,h₀,h₁,weight⟩ := fourth_witness hj cls red
  obtain ⟨a,s,hs,tr⟩ := signed_translation h weight c₁ c₂ hi hk
  have hu : IsUnit t := by
    rw [hi]
    exact (ZMod.isUnit_iff_coprime 11 (j+1)).mpr c₁ |>.pow i
  exact adjacent_periods hu weight h₀ h₁ hs tr

theorem common_multiplier_exclusion {j : ℕ} (hj : 0<j) (cls : 30∣j+1)
    (c₁ : Nat.Coprime 11 (j+1)) (c₂ : Nat.Coprime 31 (j+1))
    {t : ZMod (j+1)} {i k : ℕ} (hi : t=11^i) (hk : t=31^k) (fail : t^periodBound≠1) :
    Irreducible ((jonesSumPolynomial 342 j).map (Int.castRingHom ℚ)) := by
  by_contra red
  obtain ⟨u,v,up,vp,ub,vb,h⟩ := common_multiplier_period hj cls red c₁ c₂ hi hk
  have div (n : ℕ) (pos : 0<n) (small : n≤402) : n∣periodBound :=
    Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨pos,small⟩)
  obtain ⟨w,eq⟩ := Nat.lcm_dvd (div u up ub) (div v vp (by omega))
  exact fail (by rw [eq,pow_mul,h,one_pow])

#print axioms common_multiplier_period
#print axioms common_multiplier_exclusion
end CunninghamChain.CyclicJones
