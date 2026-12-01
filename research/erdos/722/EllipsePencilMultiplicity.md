# Four-point incidence in a family of circle designs

Put \(q=2^{2m+1}\), \(m\ge1\). On the same \(q^2+1\) labels, prescribe any label as infinity. There are \(q(q-1)/2\) distinct labelled Miquelian Steiner systems \(S(3,q+1,q^2+1)\) with the same affine lines through infinity. Fix any three noncollinear affine points \(O,E,H\) and take a fourth affine point \(Z\) distinct from all three. The number of systems with a block containing these four specified labels is

- \(q/2\) when no three are collinear and the four points do not form a parallelogram.
- zero otherwise.

For three collinear affine points and infinity, or four affine points on one line, the block obtained by adjoining infinity to that line belongs to every system. Infinity and three noncollinear affine points never share a block. All labels and all affine frames in the statement use the same family of systems. The pinned problem asks for existence for all sufficiently large admissible orders at fixed rank and block size. [Labelled theorem](Erdos722LabelledQuartetSpectrum.lean) · [Shared lines and rejections](Erdos722AlignedClassicalQuartets.lean) · [Pinned Erdős 722](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean)

In coordinates \(O=(0,0), E=(1,0), H=(0,1)\), write \(Z=(u,v)\). Collinearity excludes \(u=0\), \(v=0\) and \(u+v=1\). The parallelogram has \((u,v)=(1,1)\). Exactly \((q-1)(q-2)\) fourth points work in each frame. In the 65-point example there are 28 classical systems, 42 attainable fourth points and 19 unattainable ones per frame. Each attainable choice occurs in four systems. A direct enumeration over \(\mathbf F_8\) checked all \(\binom{65}{4}=677{,}040\) four-sets against all 28 designs, using 12,544 distinct ordinary circles and 72 common line blocks. Exactly 395,136 four-sets occur in four designs, 9,072 occur in all 28, and 272,832 occur in none. Of the 9,072 common four-sets, 4,032 include infinity and 5,040 are contained in affine lines. [Frame count and order-eight specialization](Erdos722EllipsePencilMultiplicity.lean)

## Counting elliptic quadratic forms

These are the classical charts in the earlier common-pencil construction. In normalized coordinates their forms are \(A x^2+xy+C y^2\), indexed once by the pairs for which \(AC\) lies in \(\{t^2+t+1:t\in\mathbf F_q\}\). The coset has \(q/2\) elements. Each chart supplies a unique ordinary circle through the three frame points. In this chart the fourth point lies on that circle precisely when
\[
 (u^2+u)A+(v^2+v)C=uv .
\]
[Chart indexing](Erdos722ClassicalChartCoefficients.lean) · [Actual block incidence](Erdos722FourPointCircleIncidence.lean) · [Common-pencil construction](CommonInversiveCirclePackings.md)

Write \(a=u^2+u,\ b=v^2+v,\ e=uv\). When \(b\ne0\), substitute \(C=(e-aA)/b\). Modulo the image of \(x\mapsto x^2+x\), the product \(AC\) agrees with \((e/b+\sqrt{a/b})A\). The coefficient is nonzero precisely when \(e^2\ne ab\). Since \(e^2+ab=uv(u+v+1)\), every eligible quartet has exactly \(q/2\) elliptic forms. Interchanging \(A,C\) handles \(b=0,\ a\ne0\). For the parallelogram the incidence equation reads \(0=1\). An invertible change of affine frame changes the product \(AC\) by an Artin–Schreier value, preserving the elliptic coset. [Coset count](Erdos722FourPointCoefficientCoset.lean) · [Pencil count](Erdos722BinaryFormPencilCount.lean) · [Frame change](Erdos722TransportedAnisotropicForms.lean)

The finite-plane conics and the Miquelian systems are classical. Alnajjarine, Lavrauw and Popiel classify projective conic pencils in even characteristic under projective changes of coordinates. The result here is the multiplicity among the previously constructed labelled systems, with the common line pencil and the exceptional affine quartets accounted for explicitly. [Alnajjarine, Lavrauw and Popiel on projective conic pencils](https://arxiv.org/abs/2104.11373) · [Steinke on classical inversive planes and their derived planes](https://ajc.maths.uq.edu.au/pdf/79/ajc_v79_p527.pdf)

<details>
<summary>Lean check of the 19 excluded fourth labels at every order-eight frame</summary>

```lean
import Erdos722LabelledQuartetSpectrum
/-! The number of missing fourth labels at any frame in the order-eight example. -/
open Finset Erdos722.OvoidSections Erdos722.InversivePacking Erdos722.EllipsePencil
open scoped Classical
noncomputable section
local instance : Fintype (GaloisField 2 3) := Fintype.ofFinite _
namespace Erdos722.EllipsePencil
theorem eight_frame_zero_count (F : Frame (GaloisField 2 3)) :
    let A : Finset (GaloisField 2 3 × GaloisField 2 3) := {(0,0),(1,0),(0,1)}
    ((univ \ A).filter (fun z ↦ (univ.filter (Covers F z.1 z.2)).card=0)).card=19 := by
  classical
  let K := GaloisField 2 3
  let A : Finset (K×K) := {(0,0),(1,0),(0,1)}
  let R := univ \ A
  let E := univ.filter (fun z : K×K ↦ Eligible z.1 z.2)
  have q : Fintype.card K=8 := by rw [←Nat.card_eq_fintype_card]; exact GaloisField.card 2 3 (by decide)
  have ce : E.card=42 := by simpa only [E,q] using (attainable_fourth_points (K:=K))
  have ca : A.card=3 := by simp [A]
  have cr : R.card=61 := by simp [R,card_sdiff_of_subset (subset_univ A),ca,q]
  have incl : E⊆R := by
    rintro ⟨u,v⟩ he
    have eligible : Eligible u v := (mem_filter.mp he).2
    have hu := eligible.1
    have hv := eligible.2.1
    simp [R,A,hu,hv]
  have eq : R.filter (fun z ↦ (univ.filter (Covers F z.1 z.2)).card=0)=R \ E := by
    ext z
    by_cases hz : z∈R
    · obtain ⟨u,v⟩ := z
      have ha := (mem_sdiff.mp hz).2
      simp only [A,mem_insert,mem_singleton] at ha
      have count := exact_quartet_count F _ (tits_field_power 1 (show Fintype.card K=2^(2*1+1) from q))
        (fun h ↦ ha (Or.inl h)) (fun h ↦ ha (Or.inr (Or.inl h))) (fun h ↦ ha (Or.inr (Or.inr h)))
      simp only [mem_filter,mem_sdiff,hz,true_and,E,mem_univ]
      rw [count,show Fintype.card (GaloisField 2 3)=8 from q]
      by_cases e : Eligible u v <;> simp [e]
    · simp [hz]
  change (R.filter _).card=19
  rw [eq,card_sdiff_of_subset incl,cr,ce]
#print axioms eight_frame_zero_count
end Erdos722.EllipsePencil
end
```

</details>

## Replay

From the pinned Formal Conjectures Lake environment pass `Erdos722LabelledQuartetSpectrum` to the notebook’s `scripts/replay-research`. Lean 4.33.1 independently kernel-checked 46 modules across 54 import edges. All eleven new objects matched their development builds. The development and independent audits agreed on 129 declarations owned by the new modules, 14 prerequisites and 15 typed scope checks. All new declarations use only the standard axioms. The canonical conjecture retains its own placeholder in the separate comparison. The displayed order-eight complement check was kernel-replayed separately. Its eight physical declarations have the expected owner and only standard axioms.