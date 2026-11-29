import HosoyaOddPrimeExclusions

/-! A sum over unit multipliers evaluates the exclusion law at composite levels. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Finset Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

def imageSize (n : ℕ) (a : (ZMod n)ˣ) := n/n.gcd (1-a.val).val

private theorem stationary {n : ℕ} [NeZero n] (M : Motion n) (b : Bool) :
    0<M.fixedCount b ↔ (if b then M.target else M.source) ∈ AddSubgroup.zmultiples (1-M.slope.val) := by
  let t := if b then M.target else M.source
  have hp : 0<M.fixedCount b ↔ ∃ i, t+M.slope.val*i=i := by
    rw [Motion.fixedCount,Finset.card_pos,Finset.filter_nonempty_iff]
    simp [Motion.apply,t]
  rw [hp]
  change (∃ i, t+M.slope.val*i=i) ↔ ∃ z : ℤ, z • (1-M.slope.val)=t
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨(i.val:ℤ),?_⟩
    rw [zsmul_eq_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    linear_combination -hi
  · rintro ⟨z,h⟩
    refine ⟨(z:ZMod n),?_⟩
    rw [zsmul_eq_mul] at h
    linear_combination -h

private theorem slope_weight {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) (x y : ZMod n) :
    excluded (Motion.fixedCount (⟨a,x,y⟩:Motion n))=
    if x∈AddSubgroup.zmultiples (1-a.val) ∧ y∉AddSubgroup.zmultiples (1-a.val) then 1 else 0 := by
  unfold excluded
  congr 1
  apply propext
  rw [show ∀ k : ℕ, k=0 ↔ ¬ 0<k from by omega,stationary,stationary]
  rfl

private theorem image_card {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) :
    Fintype.card (AddSubgroup.zmultiples (1-a.val))=imageSize n a := by
  rw [Fintype.card_zmultiples]
  simpa only [ZMod.natCast_zmod_val,imageSize] using ZMod.addOrderOf_coe (1-a.val).val (NeZero.ne n)

private theorem rows {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) :
    (∑ x : ZMod n, ∑ y : ZMod n, excluded (Motion.fixedCount (⟨a,x,y⟩:Motion n)))=
    (imageSize n a:ℝ)*(n-imageSize n a:ℝ) := by
  let H := AddSubgroup.zmultiples (1-a.val)
  let P := univ.filter (fun x : ZMod n => x∈H)
  have cp : P.card=imageSize n a := by
    rw [←image_card]
    exact Fintype.card_subtype _ |>.symm
  have cover : (univ.filter (fun x : ZMod n => x∉H))=Pᶜ := by ext x; simp [P]
  have le : imageSize n a ≤ n := by rw [←cp]; exact (Finset.card_le_univ P).trans_eq (ZMod.card n)
  simp_rw [slope_weight]
  change (∑ x : ZMod n, ∑ y : ZMod n, if x∈H ∧ y∉H then (1:ℝ) else 0)=_
  simp only [ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero]
  have row : (∑ y : ZMod n, if y∉H then (1:ℝ) else 0)=((n-imageSize n a:ℕ):ℝ) := by
    rw [Finset.sum_boole,cover,Finset.card_compl,ZMod.card,cp]
  rw [row,←Finset.sum_filter]
  change (∑ _ ∈ P, ((n-imageSize n a:ℕ):ℝ))=_
  simp only [Finset.sum_const,cp,nsmul_eq_mul,Nat.cast_sub le]

/-- For a unit multiplier a let h=n/gcd(n,1−a). Of the n² shift pairs,
h(n−h) fix a source root and no target root. -/
theorem composite_law {n : ℕ} [NeZero n] :
    law (n:=n) excluded =
    (∑ a : (ZMod n)ˣ, (imageSize n a:ℝ)*(n-imageSize n a:ℝ))/((n.totient:ℝ)*(n:ℝ)^2) := by
  let w := fun p : (ZMod n)ˣ × ZMod n × ZMod n => excluded (Motion.fixedCount (Motion.coordinates.symm p))
  have sum : (∑ M : Motion n, excluded M.fixedCount)=∑ p,w p := Equiv.sum_comp Motion.coordinates w
  change (∑ M : Motion n, excluded M.fixedCount)/Fintype.card (Motion n)=_
  rw [sum,Fintype.card_congr Motion.coordinates,Fintype.card_prod,Fintype.card_prod,ZMod.card_units_eq_totient,ZMod.card]
  simp_rw [Fintype.sum_prod_type]
  change (∑ a : (ZMod n)ˣ, ∑ x : ZMod n, ∑ y : ZMod n, excluded (Motion.fixedCount (⟨a,x,y⟩:Motion n)))/_=_
  simp only [rows,Nat.cast_mul,sq]

#print axioms composite_law
end
end Arxiv.«2211.10788».OddHosoyaAction
