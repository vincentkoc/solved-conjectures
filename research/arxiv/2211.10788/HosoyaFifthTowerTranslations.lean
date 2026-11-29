import HosoyaQuinticTranslationLaw
import Mathlib.GroupTheory.Abelianization.Defs

/-! Both Hosoya fifth-root translations survive after adjoining higher roots of unity. -/
namespace Arxiv.«2211.10788».FifthTower
open Polynomial QuinticTests Erdos478.FrobeniusCounts
open scoped commutatorElement
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] (r : Data K)

private theorem inversion : ∃ c : Aut K, c r.z=r.z⁻¹ := by
  have hp : IsPrimitiveRoot r.z⁻¹ 5 := by
    constructor
    · rw [inv_pow,r.primitive.pow_eq_one,inv_one]
    · intro n hn
      rw [inv_pow,inv_eq_one] at hn
      exact r.primitive.dvd_of_pow_eq_one _ hn
  apply (Normal.minpoly_eq_iff_mem_orbit K).mp
  rw [←cyclotomic_eq_minpoly_rat hp (by decide),←cyclotomic_eq_minpoly_rat r.primitive (by decide)]

omit [IsGalois ℚ K] in
private theorem in_derived (c h : Aut K) : (c*h)*(h*c)⁻¹ ∈ commutator (Aut K) := by
  have eq : (c*h)*(h*c)⁻¹=⁅c,h⁆ := by simp only [mul_inv_rev,commutatorElement_def,mul_assoc]
  rw [eq,commutator_eq_closure]
  exact Subgroup.subset_closure (commutator_mem_commutatorSet c h)

omit [IsGalois ℚ K] in
theorem derived_fixes_root {n : ℕ} [NeZero n] {z : K} (hz : IsPrimitiveRoot z n)
    (g : commutator (Aut K)) : g.val z=z := by
  have e : hz.autToPow ℚ g.val=hz.autToPow ℚ 1 :=
    (Abelianization.commutator_subset_ker (hz.autToPow ℚ) g.prop).trans (map_one _).symm
  rw [←hz.autToPow_spec ℚ,e]
  exact hz.autToPow_spec ℚ (1 : Aut K)

omit [IsGalois ℚ K] in
private theorem map_phase (g : Aut K) (i : ZMod 5) :
    g (r.phase i)=(g r.z)^i.val := by simp [Data.phase]

omit [IsGalois ℚ K] in
private theorem comm_shifts (c : Aut K) (hc : c r.z=r.z⁻¹) (h : r.cyclo)
    (b : Bool) : ((c*h.val)*(h.val*c)⁻¹) (r.lift b)=
      r.lift b*r.phase (-(2*r.shift h b)) := by
  let k : Aut K := (c*h.val)*(h.val*c)⁻¹
  have fix : k r.z=r.z := derived_fixes_root r.primitive ⟨k,in_derived c h.val⟩
  have hf : h.val r.z=r.z := h.prop
  obtain ⟨d,hd⟩ := r.translate (r.lift_ne b) (r.orientation_preserved b c (Or.inr hc))
  let a := r.shift h b
  have left : (c*h.val) (r.lift b)=r.lift b*r.phase (d-a) := by
    change c (h.val (r.lift b))=_
    rw [r.shift_spec,map_mul,hd,map_phase r c,hc,inv_pow,sub_eq_add_neg,r.phase_add,r.phase_neg]
    simp [a,Data.phase,mul_assoc]
  have right : (h.val*c) (r.lift b)=r.lift b*r.phase (a+d) := by
    change h.val (c (r.lift b))=_
    rw [hd,map_mul,r.shift_spec,map_phase r h.val,hf,r.phase_add]
    simp [a,Data.phase,mul_assoc]
  have comp : k*(h.val*c)=c*h.val := by dsimp only [k]; group
  have eq := congrArg (fun g : Aut K => g (r.lift b)) comp
  change k ((h.val*c) (r.lift b))=(c*h.val) (r.lift b) at eq
  rw [right,map_mul,map_phase r k,fix,left] at eq
  change k (r.lift b)*r.phase (a+d)=r.lift b*r.phase (d-a) at eq
  apply mul_right_cancel₀ (r.phase_ne (a+d))
  change k (r.lift b)*r.phase (a+d)=_
  rw [eq,mul_assoc,←r.phase_add]
  congr 2
  change d-a= -(2*a)+(a+d)
  ring

/-- Each pair of translations on the two fifth radicals occurs even in the
commutator subgroup of the Galois group of the common normal field. -/
theorem fifth_shifts_in_derived (sp : ∀ b, (DicksonModels.model K 5 b).Splits)
    (x y : ZMod 5) : ∃ k : commutator (Aut K),
      k.val (r.lift false)=r.lift false*r.phase x ∧ k.val (r.lift true)=r.lift true*r.phase y := by
  obtain ⟨c,hc⟩ := inversion r
  obtain ⟨h,hh⟩ := Data.translations_surjective_of_splits sp r (Multiplicative.ofAdd (2*x,2*y))
  have pair := congrArg Multiplicative.toAdd hh
  change (r.shift h false,r.shift h true)=(2*x,2*y) at pair
  refine ⟨⟨(c*h.val)*(h.val*c)⁻¹,in_derived c h.val⟩,?_,?_⟩
  · rw [comm_shifts r c hc,Prod.mk.inj pair |>.1]
    congr 2
    exact (by decide : ∀ x : ZMod 5, -(2*(2*x))=x) x
  · rw [comm_shifts r c hc,Prod.mk.inj pair |>.2]
    congr 2
    exact (by decide : ∀ y : ZMod 5, -(2*(2*y))=y) y

#print axioms fifth_shifts_in_derived
#print axioms derived_fixes_root
end
end Arxiv.«2211.10788».FifthTower

namespace Arxiv.«2211.10788».FifthTower
noncomputable section
abbrev modulus (e : ℕ) := 5^(e+1)
abbrev Residue (e : ℕ) := ZMod (modulus e)
abbrev Vector (e : ℕ) := Multiplicative (Residue e × Residue e)
def reduce (e : ℕ) : Residue e →+* ZMod 5 := ZMod.castHom (dvd_pow_self 5 (Nat.succ_ne_zero e)) _

private theorem unit_of_reduction {e : ℕ} {a : Residue e} (h : reduce e a≠0) : IsUnit a := by
  rw [←ZMod.natCast_zmod_val a]
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 5) (Nat.succ_pos e)).mpr
  intro hd
  apply h
  rw [←ZMod.natCast_zmod_val a,map_natCast]
  exact (ZMod.natCast_eq_zero_iff ..).mpr hd

/-- Two independent coordinate translations in the mod-five quotient suffice
for surjectivity at every finite fifth-power level. -/
theorem lift_translation_basis {G : Type*} [Group G] {e : ℕ} (f : G →* Vector e)
    (basis : ∀ x y : ZMod 5, ∃ g, reduce e (f g).toAdd.1=x ∧ reduce e (f g).toAdd.2=y) :
    Function.Surjective f := by
  obtain ⟨g,hg₁,hg₂⟩ := basis 1 0
  obtain ⟨h,hh₁,hh₂⟩ := basis 0 1
  let a := (f g).toAdd.1
  let b := (f g).toAdd.2
  let c := (f h).toAdd.1
  let d := (f h).toAdd.2
  let det := a*d-b*c
  have hu : IsUnit det := unit_of_reduction (by
    simp only [det,a,b,c,d,map_sub,map_mul,hg₁,hg₂,hh₁,hh₂]; decide)
  obtain ⟨u,hu⟩ := hu
  let v : Residue e := ↑u⁻¹
  have inv : det*v=1 := by rw [←hu]; exact u.mul_inv
  intro w
  let x := w.toAdd.1
  let y := w.toAdd.2
  let i := (d*x-c*y)*v
  let j := (a*y-b*x)*v
  refine ⟨g^i.val*h^j.val,?_⟩
  rw [map_mul,map_pow,map_pow]
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul,toAdd_pow]
  apply Prod.ext
  · change i.val • a+j.val • c=x
    simp only [nsmul_eq_mul,ZMod.natCast_zmod_val]
    calc
      _ = x*(det*v) := by dsimp only [i,j,det]; ring
      _ = x := by rw [inv,mul_one]
  · change i.val • b+j.val • d=y
    simp only [nsmul_eq_mul,ZMod.natCast_zmod_val]
    calc
      _ = y*(det*v) := by dsimp only [i,j,det]; ring
      _ = y := by rw [inv,mul_one]

#print axioms lift_translation_basis
end
end Arxiv.«2211.10788».FifthTower
