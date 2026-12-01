import Green31EquidistantParallelogram
import Green31UnrestrictedDoubling

/-! # Flipping one orientation in a saturated XOR fibre -/

open Green31XorOrientations Green31XorBiasProfile Green31ProfileEquality
open Green31EquidistantParallelogram Green31UnrestrictedDoubling

namespace Green31OrientationFlip

variable {n : ℕ}

private theorem bit_keep : ∀ a b c d : ZMod 2, a+b=c+d → (a≠b → c=a) →
    bitDist a c + bitDist a b = bitDist a d := by decide

private theorem bit_flip : ∀ a b c d : ZMod 2, a+b=c+d → a≠b → c=b →
    bitDist a c + bitDist a b = bitDist a d + 2 := by decide

theorem choose_flip {S : Finset (𝔽₂ n)} {a b : 𝔽₂ n} {i : Fin n} (hi : a i ≠ b i)
    (hsat : Function.Surjective (orientation S (a+b))) :
    ∃ c ∈ S, ∃ d ∈ S, c≠d ∧ a+b=c+d ∧ a≠c ∧
      (hd a c + hd a b = hd a d + 2) ∧
      (∀ j, j≠i → a j≠b j → c j=a j) := by
  have bits : ∀ x y : ZMod 2, x+y ≠ 0 ↔ x≠y := by decide
  have hmem (j : Fin n) (h : a j≠b j) : j ∈ support (a+b) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _,(bits ..).2 h⟩
  let f (j : ↥(support (a+b))) := if j.val=i then b j else a j
  obtain ⟨⟨⟨c,d⟩,hp⟩,he⟩ := hsat f
  obtain ⟨hcd,hpar⟩ := Finset.mem_filter.1 hp
  obtain ⟨hc,hd',hneq⟩ := Finset.mem_offDiag.1 hcd
  change c+d=a+b at hpar
  have hci : c i=b i := by simpa [orientation,f] using congrFun he ⟨i,hmem i hi⟩
  have hkeep (j : Fin n) (hji : j≠i) (hab : a j≠b j) : c j=a j := by
    simpa [orientation,f,hji] using congrFun he ⟨j,hmem j hab⟩
  refine ⟨c,hc,d,hd',hneq,hpar.symm,fun hac => hi ((congrFun hac i).trans hci),?_,hkeep⟩
  have hbit (j : Fin n) : bitDist (a j) (c j) + bitDist (a j) (b j) =
      bitDist (a j) (d j) + (if j=i then 2 else 0) := by
    by_cases heq : j=i
    · subst j
      simpa using bit_flip _ _ _ _ (congrFun hpar.symm i) hi hci
    · simpa [heq] using bit_keep _ _ _ _ (congrFun hpar.symm j) (hkeep j heq)
  have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => hbit j)
  simpa [Finset.sum_add_distrib,← hd_sum] using hh

#print axioms choose_flip
end Green31OrientationFlip
