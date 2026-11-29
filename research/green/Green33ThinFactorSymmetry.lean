import Green33UnitCharacterProfile
import Green33ReflectedDifferenceTargets

/-! Reflection of one-overlapped finite abelian factors, a theorem of
Shinohara. The proof uses the integer count profiles for addition and
subtraction and cancellation of nonzero character sums. -/
namespace Green33ThinFactor
open Finset Green33SlideConcentration Green33TotientObstruction
open scoped Classical ComplexConjugate Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem counts_eq {I:Type} [Fintype I] (f g:I→G)
    (equal:∀ χ:AddChar G ℂ,χ≠0 → (∑ x:I,χ (f x))=∑ x:I,χ (g x)) (z:G):
    counts f z=counts g z := by
  have freq (χ:AddChar G ℂ):transform (fun w=>(counts f w:ℂ)) χ=transform (fun w=>(counts g w:ℂ)) χ:=by
    rw [transform_counts,transform_counts]
    by_cases ne:χ=0
    · simp [ne]
    exact equal χ ne
  have h:=invert (fun w=>(counts f w:ℂ)) z
  simp_rw [freq] at h
  rw [invert] at h
  have pos:(Fintype.card G:ℂ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  exact_mod_cast (mul_left_cancel₀ pos h.symm)

private theorem second_mirror (A C:Finset G) (full:A+C=univ) (size:A.card*C.card=Fintype.card G+1) :
    ∃ s,reflected C s := by
  let F (p:A×C):G:=(p.1:G)+(p.2:G)
  let L (p:A×C):G:=(p.1:G)-(p.2:G)
  have surj:Function.Surjective F:=by
    intro x;obtain ⟨a,ha,c,hc,eq⟩:=mem_add.mp (show x∈A+C from full ▸ mem_univ _)
    exact ⟨(⟨a,ha⟩,⟨c,hc⟩),eq⟩
  have card:Fintype.card (A×C)=Fintype.card G+1:=by simpa only [Fintype.card_prod,Fintype.card_coe] using size
  obtain ⟨z,values⟩:=full_profile F surj card
  let a (χ:AddChar G ℂ):ℂ:=∑ x:A,χ (x:G)
  let c (χ:AddChar G ℂ):ℂ:=∑ y:C,χ (y:G)
  have prod (χ:AddChar G ℂ):(∑ p:A×C,χ (F p))=a χ*c χ:=by
    simp only [F,Fintype.sum_prod_type,AddChar.map_add_eq_mul,←mul_sum,←sum_mul,a,c]
  have diff (χ:AddChar G ℂ):(∑ p:A×C,χ (L p))=a χ*conj (c χ):=by
    simp only [L,sub_eq_add_neg,Fintype.sum_prod_type,AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv,
      AddChar.inv_apply_eq_conj,←mul_sum,←sum_mul,a,c,map_sum]
  have phased (χ:AddChar G ℂ) (ne:χ≠0):a χ*c χ=χ z:=(prod χ).symm.trans (profile_spectrum F z values χ ne)
  have ones (χ:AddChar G ℂ) (ne:χ≠0):‖∑ p:A×C,χ (L p)‖=1:=by
    rw [diff,norm_mul,RCLike.norm_conj,←norm_mul,phased χ ne,χ.norm_apply]
  obtain ⟨w,other⟩:=unit_profile L card ones
  refine ⟨z-w,?_⟩
  let left (x:C):G:=z-w-(x:G)
  let idC (x:C):G:=x
  have equal (χ:AddChar G ℂ) (ne:χ≠0):(∑ x:C,χ (left x))=∑ x:C,χ (idC x):=by
    have phase:a χ*conj (c χ)=χ w:=(diff χ).symm.trans (profile_spectrum L w other χ ne)
    have nz:a χ≠0:=by
      intro zero
      have h:=phased χ ne
      rw [zero,zero_mul] at h
      have norm:=χ.norm_apply z
      rw [←h,norm_zero] at norm;norm_num at norm
    have shift:χ (z-w)*χ w=χ z:=by rw [←χ.map_add_eq_mul,sub_add_cancel]
    change (∑ x:C,χ (z-w-(x:G)))=c χ
    have e:(∑ x:C,χ (z-w-(x:G)))=χ (z-w)*conj (c χ):=by
      simp only [c,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj,map_sum,←mul_sum]
    rw [e]
    apply mul_left_cancel₀ nz
    calc
      _=χ (z-w)*(a χ*conj (c χ)):=by ring
      _=_:=by rw [phase,shift,phased χ ne]
  intro y hy
  have pos:0<counts left (z-w-y):=card_pos.mpr ⟨⟨y,hy⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  rw [counts_eq left idC equal] at pos
  obtain ⟨x,hx⟩:=card_pos.mp pos
  exact (show (x:G)=z-w-y from (mem_filter.mp hx).2) ▸ x.property

/-- Shinohara's symmetry theorem, in the reflection-centre convention.
Both factors may be used in a different surrounding covering problem. -/
theorem one_overlapped_reflections (A C:Finset G) (full:A+C=univ) (size:A.card*C.card=Fintype.card G+1) :
    ∃ s u,reflected A s ∧ reflected C u := by
  obtain ⟨s,ra⟩:=second_mirror C A (by rwa [add_comm]) (by rwa [Nat.mul_comm])
  obtain ⟨u,rc⟩:=second_mirror A C full size
  exact ⟨s,u,ra,rc⟩

#print axioms one_overlapped_reflections
end Green33ThinFactor
