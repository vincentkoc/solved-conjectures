import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic

/-! Full translation groups for two independent radicals of arbitrary common order. -/
namespace Arxiv.«2211.10788».HosoyaRadicalClasses
noncomputable section
open scoped Classical

variable {E L : Type*} [Field E] [Field L] [Algebra E L] {n : ℕ} [NeZero n]

private def shift {a : E} {r : L} (nr : r ≠ 0) (hr : r^n=algebraMap E L a)
    (g : Gal(L/E)) : rootsOfUnity n L := by
  let u := Units.mk0 (g r/r) (div_ne_zero (by simpa only [map_zero] using g.injective.ne nr) nr)
  refine ⟨u,(mem_rootsOfUnity' n u).mpr ?_⟩
  change (g r/r)^n=1
  rw [div_pow,←map_pow,hr,g.commutes,div_self]
  rw [←hr]
  exact pow_ne_zero _ nr

omit [NeZero n] in
private theorem shift_spec {a : E} {r : L} (nr : r≠0) (hr : r^n=algebraMap E L a)
    (g : Gal(L/E)) : g r=((shift nr hr g : Lˣ):L)*r := by
  change g r=g r/r*r
  rw [div_mul_cancel₀ _ nr]

private theorem roots_fixed {ζ : E} (prim : IsPrimitiveRoot ζ n) (g : Gal(L/E))
    (u : rootsOfUnity n L) : g ((u:Lˣ):L)=((u:Lˣ):L) := by
  have p := prim.map_of_injective (algebraMap E L).injective
  obtain ⟨i,_,hi⟩ := p.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' ..).mp u.property)
  rw [←hi,map_pow,g.commutes]

private def shiftHom {ζ a : E} (prim : IsPrimitiveRoot ζ n) {r : L} (nr : r≠0)
    (hr : r^n=algebraMap E L a) : Gal(L/E) →* rootsOfUnity n L where
  toFun := shift nr hr
  map_one' := by apply rootsOfUnity.coe_injective; change r/r=1; rw [div_self nr]
  map_mul' g h := by
    apply rootsOfUnity.coe_injective
    change g (h r)/r=((shift nr hr g:Lˣ):L)*((shift nr hr h:Lˣ):L)
    rw [shift_spec nr hr h,map_mul,roots_fixed prim g,shift_spec nr hr g]
    field_simp

private abbrev Roots (n : ℕ) (L : Type*) [Field L] := rootsOfUnity n L × rootsOfUnity n L

private def character (H : Subgroup (Roots n L)) (ij : Fin n × Fin n) : H →* L where
  toFun x := ((x.1.1:Lˣ):L)^ij.1.val * ((x.1.2:Lˣ):L)^ij.2.val
  map_one' := by simp
  map_mul' x y := by
    change (((x.1.1:Lˣ):L)*((y.1.1:Lˣ):L))^_ * (((x.1.2:Lˣ):L)*((y.1.2:Lˣ):L))^_ = _
    simp only [mul_pow]
    ring

private theorem full_of_characters (H : Subgroup (Roots n L))
    (sep : Function.Injective (character H)) : H=⊤ := by
  let := Fintype.ofFinite H
  have independent := (linearIndependent_monoidHom H L).comp (character H) sep
  have bound := independent.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin] at bound
  apply H.eq_top_of_card_eq
  apply le_antisymm (Subgroup.card_le_card_group _)
  change Nat.card (rootsOfUnity n L × rootsOfUnity n L) ≤ Nat.card H
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=H)]
  exact (Nat.mul_le_mul (card_rootsOfUnity L n) (card_rootsOfUnity L n)).trans bound

private theorem bounded_equal {i k : Fin n} (h : n ∣ i.val+(n-k.val)) : i=k := by
  obtain ⟨d,hd⟩ := h
  have pos := NeZero.pos n
  have hi := i.isLt
  have hk := k.isLt
  have small : d<2 := by
    by_contra! ge
    have bound := Nat.mul_le_mul_left n ge
    omega
  interval_cases d <;> simp_all <;> apply Fin.ext <;> omega

/-- In a finite normal splitting field the two Kummer translations can be specified
independently if the only nth-power relations have both exponents divisible by n. -/
theorem independent_translations [FiniteDimensional E L] [IsGalois E L]
    {ζ a b : E} (prim : IsPrimitiveRoot ζ n) {r s : L}
    (nr : r≠0) (ns : s≠0) (hr : r^n=algebraMap E L a) (hs : s^n=algebraMap E L b)
    (ind : ∀ i j : ℕ, (∃ y : E, y^n=a^i*b^j) → n∣i ∧ n∣j)
    (u v : rootsOfUnity n L) :
    ∃ g : Gal(L/E), g r=((u:Lˣ):L)*r ∧ g s=((v:Lˣ):L)*s := by
  let p := (shiftHom prim nr hr).prod (shiftHom prim ns hs)
  let H := p.range
  have sep : Function.Injective (character H) := by
    intro i k same
    let I := i.1.val+(n-k.1.val)
    let J := i.2.val+(n-k.2.val)
    let w := r^I*s^J
    have fixed (g : Gal(L/E)) : g w=w := by
      let U : L := ((shift nr hr g : Lˣ):L)
      let V : L := ((shift ns hs g : Lˣ):L)
      have uN : U^n=1 := (mem_rootsOfUnity' ..).mp (shift nr hr g).property
      have vN : V^n=1 := (mem_rootsOfUnity' ..).mp (shift ns hs g).property
      have chars := DFunLike.congr_fun same (p.rangeRestrict g)
      change U^i.1.val*V^i.2.val=U^k.1.val*V^k.2.val at chars
      have eq : U^I*V^J=1 := by
        calc
          U^I*V^J = (U^i.1.val*V^i.2.val)*(U^(n-k.1.val)*V^(n-k.2.val)) := by
            simp only [I,J,pow_add]; ring
          _ = U^(k.1.val+(n-k.1.val))*V^(k.2.val+(n-k.2.val)) := by rw [chars,pow_add,pow_add]; ring
          _ = 1 := by rw [Nat.add_sub_of_le k.1.isLt.le,Nat.add_sub_of_le k.2.isLt.le,uN,vN,one_mul]
      change g (r^I*s^J)=r^I*s^J
      rw [map_mul,map_pow,map_pow,shift_spec nr hr g,shift_spec ns hs g]
      change (U*r)^I*(V*s)^J=r^I*s^J
      calc
        (U*r)^I*(V*s)^J = (U^I*V^J)*(r^I*s^J) := by rw [mul_pow,mul_pow]; ring
        _ = _ := by rw [eq,one_mul]
    obtain ⟨y,hy⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed _).mpr fixed)
    have yp : y^n=a^I*b^J := by
      apply (algebraMap E L).injective
      rw [map_pow,hy,map_mul,map_pow,map_pow,←hr,←hs]
      change (r^I*s^J)^n=(r^n)^I*(s^n)^J
      rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul]
      rw [Nat.mul_comm I n,Nat.mul_comm J n]
    obtain ⟨di,dj⟩ := ind I J ⟨y,yp⟩
    exact Prod.ext (bounded_equal di) (bounded_equal dj)
  have top := full_of_characters H sep
  have mem : (u,v) ∈ p.range := by
    change (u,v) ∈ H
    rw [top]
    exact Subgroup.mem_top _
  obtain ⟨g,hg⟩ := mem
  have eu : shift nr hr g = u := congrArg Prod.fst hg
  have ev : shift ns hs g = v := congrArg Prod.snd hg
  exact ⟨g,eu ▸ shift_spec nr hr g,ev ▸ shift_spec ns hs g⟩

#print axioms independent_translations

/-- If the two radicals generate the extension, independent translations give its exact degree. -/
theorem radical_pair_degree [FiniteDimensional E L] [IsGalois E L]
    {ζ a b : E} (prim : IsPrimitiveRoot ζ n) {r s : L}
    (nr : r≠0) (ns : s≠0) (hr : r^n=algebraMap E L a) (hs : s^n=algebraMap E L b)
    (ind : ∀ i j : ℕ, (∃ y : E, y^n=a^i*b^j) → n∣i ∧ n∣j)
    (gen : Algebra.adjoin E ({r,s}:Set L)=⊤) : Module.finrank E L = n^2 := by
  let p := (shiftHom prim nr hr).prod (shiftHom prim ns hs)
  have inj : Function.Injective p := by
    intro g h eq
    have r_eq : g r=h r := by
      rw [shift_spec nr hr g,shift_spec nr hr h]
      exact congrArg (fun z : rootsOfUnity n L => ((z:Lˣ):L)*r) (congrArg Prod.fst eq)
    have s_eq : g s=h s := by
      rw [shift_spec ns hs g,shift_spec ns hs h]
      exact congrArg (fun z : rootsOfUnity n L => ((z:Lˣ):L)*s) (congrArg Prod.snd eq)
    have hom : g.toAlgHom=h.toAlgHom := AlgHom.ext_of_adjoin_eq_top gen (by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl|h
      · exact r_eq
      obtain rfl := Set.mem_singleton_iff.mp h
      exact s_eq)
    exact AlgEquiv.ext (fun x => DFunLike.congr_fun hom x)
  have surj : Function.Surjective p := by
    rintro ⟨u,v⟩
    obtain ⟨g,gr,gs⟩ := independent_translations prim nr ns hr hs ind u v
    refine ⟨g,Prod.ext (rootsOfUnity.coe_injective ?_) (rootsOfUnity.coe_injective ?_)⟩
    · change g r/r=((u:Lˣ):L)
      rw [gr,mul_div_cancel_right₀ _ nr]
    · change g s/s=((v:Lˣ):L)
      rw [gs,mul_div_cancel_right₀ _ ns]
  have card := Nat.card_congr (Equiv.ofBijective p ⟨inj,surj⟩)
  rw [←IsGalois.card_aut_eq_finrank E L,card,Nat.card_prod,
    (prim.map_of_injective (algebraMap E L).injective).card_rootsOfUnity,sq]

#print axioms radical_pair_degree

end
end Arxiv.«2211.10788».HosoyaRadicalClasses
