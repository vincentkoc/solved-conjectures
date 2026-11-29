import HosoyaSignedObstruction

/-! A fixed common-divisor bound from two affine exponents in the projective unit group. -/
namespace Arxiv.«2211.10788».HosoyaAffineAlgebra
open QuadraticAlgebra

structure AffineSite where
  side : HosoyaNeighbor
  offset : ℕ
  step : ℕ
  deriving DecidableEq

def AffineSite.value (u : AffineSite) (t : ℕ) := u.side.value (u.offset+u.step*t)
def AffineSite.origin (u : AffineSite) := signedIndex u.side (u.offset+2)
def AffineSite.slope (u : AffineSite) := signedIndex u.side u.step

private theorem exponent_eq (u : AffineSite) (t : ℕ) :
    signedIndex u.side (u.offset+u.step*t+2)=u.origin+u.slope*t := by
  rcases u with ⟨s,r,d⟩;cases s <;> simp [AffineSite.origin,AffineSite.slope,signedIndex] <;> ring

private theorem eliminate {G : Type*} [Group G] (x d : G) (r s a b t : ℤ)
    (hu : x^(r+a*t)=d) (hv : x^(s+b*t)=d) :
    x^(a*s-b*r)*d^(b-a)=1 := by
  have h : x^(b*r-a*s)=d^(b-a) := calc
    _ = (x^(r+a*t))^b * ((x^(s+b*t))^a)⁻¹ := by
      rw [←zpow_mul,←zpow_mul,←zpow_sub];congr 1;ring
    _ = _ := by rw [hu,hv,zpow_sub]
  rw [←h,←zpow_add];simp

private theorem reduce_root (q : ℕ) :
    Units.map (modFibAlg q).toMonoidHom (rootUnit ℤ)=rootUnit (ZMod q) := by
  apply Units.ext
  exact modFibAlg_omega q

private theorem obstruction_mod {q : ℕ} (d : (FibAlg (ZMod q))ˣ) (hd : d.val=ω-4)
    (k : ℤ) (e : ℕ) (h : project (ZMod q) (rootUnit (ZMod q))^k*project (ZMod q) d^e=1) :
    q ∣ (obstructionCoeff k e).im.natAbs := by
  let z := rootUnit (ZMod q)^k*d^e
  have scalar : project (ZMod q) z=1 := by
    dsimp only [z]
    rw [map_mul,map_zpow,map_pow];exact h
  obtain ⟨c,hc⟩ := (QuotientGroup.eq_one_iff z).mp scalar
  have zi : z.val.im=0 := by rw [←hc];change (algebraMap (ZMod q) (FibAlg (ZMod q)) c.val).im=0;simp
  have red : modFibAlg q (obstructionCoeff k e) = z.val := by
    have pow := congrArg Units.val (map_zpow (Units.map (modFibAlg q).toMonoidHom) (rootUnit ℤ) k)
    rw [reduce_root] at pow
    change modFibAlg q ((rootUnit ℤ)^k).val=((rootUnit (ZMod q))^k).val at pow
    simp only [obstructionCoeff,map_mul,map_pow,map_sub,map_ofNat,modFibAlg_omega,z,
      Units.val_mul,Units.val_pow_eq_pow_val,hd,pow]
  have hz : ((obstructionCoeff k e).im:ZMod q)=0 :=
    (congrArg QuadraticAlgebra.im red).trans zi
  exact_mod_cast Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz)

theorem common_divides_obstruction (u v : AffineSite) (ordered : u.slope≤v.slope)
    (q t : ℕ) (hu : q∣u.value t) (hv : q∣v.value t) :
    q∣(obstructionCoeff (u.slope*v.origin-v.slope*u.origin) (v.slope-u.slope).toNat).im.natAbs := by
  obtain ⟨du,duv,eu⟩ := project_at_hit u.side _ hu
  obtain ⟨dv,dvv,ev⟩ := project_at_hit v.side _ hv
  have eq : dv=du := Units.ext (dvv.trans duv.symm)
  rw [eq,exponent_eq] at ev
  rw [exponent_eq] at eu
  apply obstruction_mod du duv
  have h := eliminate (G:=Projective (ZMod q)) _ _ u.origin v.origin u.slope v.slope (t:ℤ) eu ev
  rw [←zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr ordered)]
  exact h

#print axioms common_divides_obstruction
end Arxiv.«2211.10788».HosoyaAffineAlgebra
