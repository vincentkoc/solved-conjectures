import HosoyaEvenMotionIndex

/-! Exact normalized cylinder masses for the multiplier and the two
translations in a finite affine group. -/
namespace Arxiv.«2211.10788».NormEuler
open OddHosoyaAction Erdos478 Erdos478.FrobeniusCounts Finset
open scoped Classical
noncomputable section

def dividesAxis {n : ℕ} (d : ℕ) (x : ZMod n) : ℝ := if d∣x.val then 1 else 0
def identityAxis {n : ℕ} (d : ℕ) (u : (ZMod n)ˣ) : ℝ := if u.val.val ≡ 1 [MOD d] then 1 else 0

theorem translation_mean {n d : ℕ} [NeZero n] [NeZero d] (dv : d∣n) :
    uniform (ZMod n) (dividesAxis d)=1/(d:ℝ) := by
  let f := (ZMod.castHom dv (ZMod d)).toAddMonoidHom
  have sur : Function.Surjective f := ZMod.castHom_surjective dv
  have h := f.ker.index_mul_card
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr sur] at h
  simp only [AddSubgroup.card_top,Nat.card_zmod] at h
  have eq (x : ZMod n) : d∣x.val ↔ x∈f.ker := by
    change d∣x.val ↔ ZMod.castHom dv (ZMod d) x=0
    rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]
  have count : (univ.filter (fun x : ZMod n => d∣x.val)).card=Nat.card f.ker := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype];simp only [eq]
  change (∑ x : ZMod n, if d∣x.val then (1:ℝ) else 0)/(Fintype.card (ZMod n):ℝ)=_
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,count,ZMod.card]
  apply (div_eq_div_iff (by exact_mod_cast NeZero.ne n) (by exact_mod_cast NeZero.ne d)).mpr
  exact_mod_cast (by simpa only [one_mul,mul_one,mul_comm] using h : Nat.card f.ker*d=1*n)

theorem slope_mean {n d : ℕ} [NeZero n] [NeZero d] (dv : d∣n) :
    uniform (ZMod n)ˣ (identityAxis d)=1/(d.totient:ℝ) := by
  let f := ZMod.unitsMap dv
  let w (u : (ZMod d)ˣ) : ℝ := if u=1 then 1 else 0
  have eq : identityAxis (n:=n) d=fun u => w (f u) := by
    funext u
    apply if_congr ?_ rfl rfl
    rw [Units.ext_iff]
    change u.val.val ≡ 1 [MOD d] ↔ ZMod.castHom dv (ZMod d) u.val=1
    rw [ZMod.castHom_apply,ZMod.cast_eq_val]
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff u.val.val 1 d).symm
  rw [eq,LowGapAction.quotient_mean f (ZMod.unitsMap_surjective dv)]
  change (∑ u : (ZMod d)ˣ, if u=1 then (1:ℝ) else 0)/(Fintype.card (ZMod d)ˣ:ℝ)=_
  simp [ZMod.card_units_eq_totient]

theorem coordinates_mean {n : ℕ} [NeZero n] (f : (ZMod n)ˣ → ℝ) (g h : ZMod n → ℝ) :
    uniform (Motion n) (fun M => f M.slope*g M.source*h M.target)=
      uniform (ZMod n)ˣ f*uniform (ZMod n) g*uniform (ZMod n) h := by
  let w (v : (ZMod n)ˣ × ZMod n × ZMod n) := f v.1*g v.2.1*h v.2.2
  have eq := Equiv.sum_comp Motion.coordinates w
  change (∑ M : Motion n,f M.slope*g M.source*h M.target)/(Fintype.card (Motion n):ℝ)=_
  rw [show (∑ M : Motion n,f M.slope*g M.source*h M.target)=∑ v,w v from eq,
    Fintype.card_congr Motion.coordinates,Fintype.card_prod,Fintype.card_prod]
  simp only [Fintype.sum_prod_type,w,mul_assoc,←mul_sum,Nat.cast_mul]
  change _=((∑ u,f u)/(Fintype.card (ZMod n)ˣ:ℝ))*(((∑ x,g x)/(Fintype.card (ZMod n):ℝ))*((∑ y,h y)/(Fintype.card (ZMod n):ℝ)))
  simp only [←sum_mul];ring

#print axioms translation_mean
#print axioms slope_mean
#print axioms coordinates_mean
end
end Arxiv.«2211.10788».NormEuler
