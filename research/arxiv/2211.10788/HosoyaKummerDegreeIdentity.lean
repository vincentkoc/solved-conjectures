import HosoyaRadicalCharacterCount
import HosoyaRadicalGaloisCharacters
import HosoyaEvenRadicalDegree

/-! Exact Kummer degree via the number of congruence classes giving powers. -/
namespace Arxiv.«2211.10788».HosoyaRadicalDegrees
open Polynomial Finset HosoyaEvenRadicals
open scoped Classical
noncomputable section

theorem kummer_mixed_count {E : Type*} [Field E] [CharZero E] {n i j : ℕ} (hi : 0 < i) (hj : 0<j) (size : n=i*j)
    {ζ a b : E} (prim : IsPrimitiveRoot ζ n) (na : a≠0) (nb : b≠0) :
    Module.finrank E ((X^n-C a)*(X^i-C b)).SplittingField *
      (univ.filter (fun p : Fin n × Fin i => ∃ y : E,y^n=a^p.1.val*b^(j*p.2.val))).card = n*i := by
  let L := ((X^n-C a)*(X^i-C b)).SplittingField
  let f := algebraMap E L
  have hn : 0<n := size ▸ Nat.mul_pos hi hj
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero i := ⟨hi.ne'⟩
  have short : IsPrimitiveRoot (ζ^j) i := by
    have h := prim.pow_of_dvd hj.ne' (show j∣n by rw [size];exact dvd_mul_left ..)
    simpa [size,Nat.mul_div_cancel _ hj] using h
  let : IsGalois E L := ⟨⟩
  let := Fintype.ofFinite (Gal(L/E))
  obtain ⟨r,s,hr,hs,gen⟩ := unequal_root_generators hn hi prim short na nb
  have nr : r≠0 := fun h => ((_root_.map_ne_zero f).mpr na) (by simpa only [h,zero_pow hn.ne'] using hr.symm)
  have ns : s≠0 := fun h => ((_root_.map_ne_zero f).mpr nb) (by simpa only [h,zero_pow hi.ne'] using hs.symm)
  let u := radicalCharacter prim nr hr
  let v := radicalCharacter short ns hs
  have faithful (g : Gal(L/E)) (gu : u g=1) (gv : v g=1) : g=1 := by
    have hr' : g r=r := (div_eq_one_iff_eq nr).mp gu
    have hs' : g s=s := (div_eq_one_iff_eq ns).mp gv
    have eq : g.toAlgHom=(1 : Gal(L/E)).toAlgHom := AlgHom.ext_of_adjoin_eq_top gen (by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl|h
      · exact hr'
      obtain rfl := Set.mem_singleton_iff.mp h
      exact hs')
    exact AlgEquiv.ext (fun x => DFunLike.congr_fun eq x)
  have test (p : Fin n × Fin i) :
      (∀ g : Gal(L/E),u g^p.1.val*v g^p.2.val=1) ↔ ∃ y : E,y^n=a^p.1.val*b^(j*p.2.val) := by
    let w := r^p.1.val*s^p.2.val
    have nw : w≠0 := mul_ne_zero (pow_ne_zero _ nr) (pow_ne_zero _ ns)
    have hw : w^n=f (a^p.1.val*b^(j*p.2.val)) := by
      dsimp only [w]
      rw [mul_pow,map_mul,map_pow,map_pow,←hr,←hs]
      simp only [←pow_mul]
      rw [Nat.mul_comm p.1.val n]
      congr 2
      nlinarith only [congrArg (fun z : ℕ => p.2.val*z) size]
    rw [←fixed_iff_radical_power prim nw hw]
    apply forall_congr'
    intro g
    change (g r/r)^p.1.val*(g s/s)^p.2.val=1 ↔ g (r^p.1.val*s^p.2.val)=w
    rw [div_pow,div_pow,div_mul_div_comm,map_mul,map_pow,map_pow,div_eq_one_iff_eq nw]
  have count := rectangular_translation_count u v (character_power prim nr hr)
    (character_power short ns hs) faithful
  have eq : (univ.filter (fun p : Fin n × Fin i => ∀ g,u g^p.1.val*v g^p.2.val=1)) =
      univ.filter (fun p : Fin n × Fin i => ∃ y : E,y^n=a^p.1.val*b^(j*p.2.val)) :=
    filter_congr fun p _ => test p
  rw [eq] at count
  change Module.finrank E L * _ = _
  rw [←IsGalois.card_aut_eq_finrank E L,Nat.card_eq_fintype_card]
  exact count.symm

theorem kummer_pair_count {E : Type*} [Field E] [CharZero E] {n : ℕ} (hn : 0<n)
    {ζ a b : E} (prim : IsPrimitiveRoot ζ n) (na : a≠0) (nb : b≠0) :
    Module.finrank E ((X^n-C a)*(X^n-C b)).SplittingField *
      (univ.filter (fun p : Fin n × Fin n => ∃ y : E,y^n=a^p.1.val*b^p.2.val)).card = n^2 := by
  simpa only [one_mul,sq] using kummer_mixed_count (n:=n) (i:=n) (j:=1) hn (by decide) (by simp) prim na nb

#print axioms kummer_mixed_count
#print axioms kummer_pair_count
end
end Arxiv.«2211.10788».HosoyaRadicalDegrees
