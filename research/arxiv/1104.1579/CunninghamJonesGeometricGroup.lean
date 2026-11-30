import CunninghamJonesPrimitiveRootGroup
import CunninghamJonesCriticalSpecialization

/-! Geometric monodromy of Morse polynomials and of the Jones geometric sums. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial IntermediateField MulAction
open scoped RatFunc Classical
noncomputable section

theorem symmetric_of_primitive_swap {G V : Type*} [Group G] [MulAction G V] [Finite V] [DecidableEq V]
    (prim : IsPreprimitive G V) (g : G) (swap : (toPermHom G V g).IsSwap) :
    Function.Surjective (toPermHom G V) := by
  let H := (toPermHom G V).range
  let φ := (toPermHom G V).rangeRestrict
  let e : V →ₑ[φ] V := ⟨id,fun _ _ => rfl⟩
  let : IsPreprimitive G V := prim
  have sub : IsPreprimitive H V := IsPreprimitive.of_surjective (f:=e) Function.surjective_id
  exact MonoidHom.range_eq_top.mp (Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem sub _
    swap ⟨g,rfl⟩)

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

theorem morse_full_symmetric (p : K[X]) (hm : p.Monic) (hd : 1<p.natDegree)
    (simple : ∀ x, p.derivative.eval x=0 → p.derivative.derivative.eval x≠0)
    (distinct : ∀ x y, p.derivative.eval x=0 → p.derivative.eval y=0 → p.eval x=p.eval y → x=y) :
    let f := genericFibre p
    Function.Bijective (toPermHom f.Gal (f.rootSet f.SplittingField)) ∧
      Module.finrank (baseField p) f.SplittingField=p.natDegree.factorial := by
  let f := genericFibre p
  have pos : 0<p.natDegree := by omega
  have shape := genericFibre_shape hm pos
  have mf := genericFibre_minpoly hm pos
  have hi : IsIntegral (baseField p) (RatFunc.X : RatFunc K) := by
    by_contra h
    exact shape.1.ne_zero (mf.trans (minpoly.eq_zero h))
  have irr : Irreducible f := by rw [show f=minpoly _ _ from mf];exact minpoly.irreducible hi
  have cov := no_intermediate_of_indecomposable p hm hd
    (fun u v h => composition_degree_le_one p u v h simple distinct)
  have prim : IsPreprimitive f.Gal (f.rootSet f.SplittingField) := by
    change IsPreprimitive (genericFibre p).Gal ((genericFibre p).rootSet (genericFibre p).SplittingField)
    rw [mf]
    exact primitive_minpoly_action _ hi (RatFunc.IntermediateField.adjoin_X _) (by rwa [←mf,shape.2])
      (simple_interval cov)
  have du : p.derivative.degree≠0 := fun e => by
    have k := natDegree_eq_zero_iff_degree_le_zero.mpr e.le
    rw [natDegree_derivative] at k;omega
  obtain ⟨c,crit⟩ := IsAlgClosed.exists_root p.derivative du
  obtain ⟨g,sw⟩ := generic_transposition hm pos irr.separable crit (simple c crit)
    (fun x eq hx => distinct x c hx crit eq)
  have bij : Function.Bijective (toPermHom f.Gal (f.rootSet f.SplittingField)) := by
    refine ⟨?_,symmetric_of_primitive_swap prim g sw⟩
    intro a b e
    apply Gal.ext
    intro x hx
    exact congrArg Subtype.val (Equiv.congr_fun e ⟨x,hx⟩)
  refine ⟨bij,?_⟩
  rw [←Gal.card_of_separable irr.separable,Nat.card_congr (Equiv.ofBijective _ bij),Nat.card_perm,
    Nat.card_eq_fintype_card,card_rootSet_eq_natDegree irr.separable (SplittingField.splits f),shape.2]

theorem jones_geometric_symmetric {n : ℕ} (hn : 1<n) :
    let f := genericFibre (geom K n)
    Function.Bijective (toPermHom f.Gal (f.rootSet f.SplittingField)) ∧
      Module.finrank (baseField (geom K n)) f.SplittingField=n.factorial := by
  have h : (n:K)≠0 := by exact_mod_cast (show n≠0 by omega)
  have k : (n:K)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
  have shape := geom_shape (K:=K) n
  simpa only [shape.2] using morse_full_symmetric (geom K n) shape.1 (by rw [shape.2];exact hn)
    (fun _ => simple_critical h k) (fun _ _ => critical_values_injective h k)

#print axioms morse_full_symmetric
#print axioms jones_geometric_symmetric
end
end CunninghamChain.JonesMonodromy
