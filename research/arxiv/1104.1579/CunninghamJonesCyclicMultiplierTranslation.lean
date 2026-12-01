import CunninghamJonesCyclicCorrelation
import CunninghamJonesCyclicPrimeSquare

/-! The common 11- and 31-power action is a signed cyclic translation. -/
namespace CunninghamChain.CyclicJones
open AddMonoidAlgebra

theorem signed_translation {N : ℕ} [NeZero N] (h : Cyc ℤ N)
    (mass : h*scale (-1) h=341^2) (c₁ : Nat.Coprime 11 N) (c₂ : Nat.Coprime 31 N)
    {t : ZMod N} {i j : ℕ} (ht₁ : t=11^i) (ht₂ : t=31^j) :
    ∃ a : ZMod N, ∃ s : ℤ, s^2=1 ∧ scale t h=single a s*h := by
  obtain ⟨v,hv⟩ := transport_341 c₁ c₂ ht₁ ht₂ h (scale (-1) h) mass
  have comm (z : Cyc ℤ N) : scale (-1) (scale t z)=scale t (scale (-1) z) := by
    simp [scale_comp,mul_comm]
  have scaled : scale t h * scale (-1) (scale t h)=341^2 := by
    rw [comm,←map_mul,mass,map_pow,map_ofNat]
  have tr : scale t h=v*h := by
    apply integer_cancel (a:=(341:ℤ)^2) (by norm_num)
    rw [Int.cast_pow,Int.cast_ofNat]
    calc
      341^2*scale t h = (scale t h*scale (-1) h)*h := by rw [←mass];ring
      _ = 341^2*(v*h) := by rw [hv];ring
  have vh : v*scale (-1) v=1 := by
    apply integer_cancel (a:=(341:ℤ)^2) (by norm_num)
    rw [Int.cast_pow,Int.cast_ofNat]
    calc
      341^2*(v*scale (-1) v) = (v*h)*scale (-1) (v*h) := by rw [map_mul,←mass];ring
      _ = 341^2*1 := by rw [←tr,scaled,mul_one]
  obtain ⟨a,s,hs,eq⟩ := weight_one v vh
  exact ⟨a,s,hs,eq ▸ tr⟩

#print axioms signed_translation
end CunninghamChain.CyclicJones
