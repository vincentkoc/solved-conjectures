import CunninghamJonesCubicOrbit
import CunninghamJonesDyadicCubicParameters

/-! Dyadic Jones parameters on the elliptic curve of conductor 3672. -/
namespace CunninghamChain.JonesCubicCurve
open JonesShiftedFour
noncomputable section

/-- Completeness of the listed generator in Cremona's row 3672l1. -/
def generatorComplete : Prop := ∀ Q : curve.Point, ∃ n : ℤ, Q=n • P

theorem parameter_point {t : ℕ} (param : cubicParameter t) (later : 3<t) :
    ∃ Q : curve.Point, gate Q := by
  obtain ⟨x,_,eq⟩ := cubic_parameter_equation param
  obtain ⟨k,hk⟩ := param.2.1
  have key : t+1=(k+1)*2 := by omega
  let y := 3*2^(k+1)
  have eqN : y^2+11=x^3+6*x := by
    rw [eq,key,pow_mul]
    dsimp [y]
    ring
  have eqQ : (y:ℚ)^2=(x:ℚ)^3+6*x-11 := by
    have H : (y:ℚ)^2+11=(x:ℚ)^3+6*x := by exact_mod_cast eqN
    linarith
  have dv : 8∣y := by
    apply dvd_mul_of_dvd_right _ 3
    exact pow_dvd_pow 2 (show 3≤k+1 by omega)
  obtain ⟨b,hb⟩ := dv
  refine ⟨.some (x:ℚ) (y:ℚ) (on_curve eqQ), (x:ℤ),(b:ℤ),1,by decide,by simp,?_⟩
  simp [hb]

theorem cubic_iff_three (gen : generatorComplete) (t : ℕ) : cubicParameter t ↔ t=3 := by
  constructor
  · intro param
    by_contra ne
    obtain ⟨Q,hit⟩ := parameter_point param (by have := param.1; omega)
    obtain ⟨n,hn⟩ := gen Q
    exact orbit_avoids n (hn ▸ hit)
  · rintro rfl
    exact ⟨by decide,by decide,2,by decide,by decide⟩

#print axioms parameter_point
#print axioms cubic_iff_three
end
end CunninghamChain.JonesCubicCurve
