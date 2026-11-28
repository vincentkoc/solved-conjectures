import Green33RobustProgressionLift

/-! Progression lifts in the cyclic group of order mQ², without coprimality assumptions. -/

open Finset Filter Green33RobustLayers Green33LayerSlides Green33StrictReduction
open scoped Pointwise Topology
namespace Green33RobustLifts
def projection (m p:ℕ+) : ZMod (m*p)→+ZMod m :=
  (ZMod.castHom (show m.val∣(m*p).val from dvd_mul_right _ _) (ZMod m)).toAddMonoidHom
theorem onto (m p:ℕ+) : Function.Surjective (projection m p) :=
  ZMod.castHom_surjective (dvd_mul_right _ _)
noncomputable def sectionMap (m p:ℕ+) := Function.surjInv (onto m p)
theorem section_right (m p:ℕ+) : Function.RightInverse (sectionMap m p) (projection m p) :=
  Function.rightInverse_surjInv _
theorem kernel_order (m p:ℕ+) : Fintype.card (projection m p).ker=p.val := by
  have eq:=Fintype.card_congr (sectionCoordinates (projection m p) _ (section_right m p))
  simp only [Fintype.card_prod,ZMod.card] at eq
  exact Nat.eq_of_mul_eq_mul_left m.pos eq
noncomputable def kernelEquiv (m p:ℕ+) : ZMod p≃+(projection m p).ker := by
  have card:Nat.card (projection m p).ker=p.val:=Nat.card_eq_fintype_card.trans (kernel_order m p)
  exact (ZMod.ringEquivCongr card.symm).toAddEquiv.trans (zmodAddCyclicAddEquiv inferInstance)

def width (k l:ℕ) : ℕ+ := ⟨k.factorial*l+1,by omega⟩

def squareOrder (Q:ℕ+) : ℕ+ := ⟨Q.val^2,pow_pos Q.pos 2⟩

noncomputable def basis {m:ℕ+} (A:Finset (ZMod m)) (l:ℕ) :
    Finset (ZMod (m*(squareOrder (width A.card l)))) :=
  let p:=squareOrder (width A.card l)
  assemble (projection m p) _ (section_right m p) (parts (Q:=(width A.card l).val)
    (projection m p) (kernelEquiv m p) A)

/-- Every shift of this explicit set is a strict basis, including when
the two factors of the ambient cyclic order share primes. -/
theorem all_slides {m:ℕ+} (A:Finset (ZMod m)) (strict:StrictCover A) (l:ℕ)
    (h:ZMod m→(projection m (squareOrder (width A.card l))).ker) :
    StrictCover (displaced (projection m _) (basis A l) h) := by
  let Q:=width A.card l
  have : NeZero Q.val:=⟨Q.pos.ne'⟩
  exact lifted_strict (Q:=Q.val) (projection m (squareOrder Q)) _ (section_right m _) (kernelEquiv m (squareOrder Q)) A strict rfl h

theorem basis_size {m:ℕ+} (A:Finset (ZMod m)) {l:ℕ} (pos:0<l) :
    (basis A l).card=A.card*(A.card.factorial+(width A.card l).val) := by
  let Q:=width A.card l
  exact lifted_size (Q:=Q.val) (projection m (squareOrder Q)) _ (section_right m _) (kernelEquiv m (squareOrder Q)) A pos rfl
#print axioms kernel_order
#print axioms all_slides
#print axioms basis_size

/-- Exact normalized cost of the lifted seed. -/
theorem basis_ratio {m:ℕ+} (A:Finset (ZMod m)) {l:ℕ} (pos:0<l) :
    ((basis A l).card:ℝ)/Real.sqrt ((m*(squareOrder (width A.card l))).val)=
      ((A.card:ℝ)/Real.sqrt m)*(1+(A.card.factorial:ℝ)/(width A.card l:ℝ)) := by
  rw [basis_size A pos,Nat.cast_mul,Nat.cast_add]
  change _/Real.sqrt ((m.val*(width A.card l).val^2:ℕ):ℝ)=_
  rw [Nat.cast_mul,Nat.cast_pow,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  field_simp
  ring
#print axioms basis_ratio

end Green33RobustLifts
