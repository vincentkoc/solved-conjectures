import Green33IntegralTraceBounds
import Green33QuotientFiberSignal

/-! Parity of the total nontrivial Fourier trace in an odd quotient. -/
namespace Green33TraceParity
open Finset Green33CoreSpectrum Green33ReflectionRigidity
variable {G K:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup K] [Fintype K] [DecidableEq K]

/-- Doubling permutes the nontrivial characters of an odd-order quotient. -/
noncomputable def doublePerm (half:∀ z:K,∃ u,u+u=z) : Equiv.Perm (Freq K) := by
  let f:=twice half
  have inj:Function.Injective f := by
    intro i j eq
    apply Subtype.ext
    ext z
    obtain ⟨a,rfl⟩:=half z
    have ev:=DFunLike.congr_fun (congrArg Subtype.val eq) a
    simpa only [f,twice,AddChar.add_apply,AddChar.map_add_eq_mul] using ev
  exact Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩

/-- Centered nonzero fibers occur in reflection pairs. Consequently the
total of the real nontrivial character coefficients is an even integer. -/
theorem trace_even (A:Finset G) (c:G) (stable:reflectedPart A c=A)
    (π:G→+K) (w:K) (center:w+w=π c) (half:∀ z:K,∃ u,u+u=z)
    {d:ℕ} (size:Fintype.card K=4*d+3) :
    ∃ t:ℤ,(∑ j:Freq K,(coeff A π w j.val).re)=2*t := by
  classical
  have di:Function.Injective (fun z:K=>z+z) := Finite.injective_iff_surjective.mpr half
  let idx:=Fintype.equivFin G
  let bit (a:G):ℤ:=if π a=w then 0 else if idx a < idx (c-a) then 1 else 0
  have flip (a:G):π (c-a)=w ↔ π a=w := by
    rw [map_sub,←center,sub_eq_iff_eq_add]
    exact ⟨fun h=>(add_left_cancel h).symm,fun h=>by rw [h]⟩
  have pair (a:G):bit a+bit (c-a)=if π a=w then 0 else 1 := by
    by_cases zero:π a=w
    · simp only [bit,zero,(flip a).mpr zero,if_true,add_zero]
    have nz:π (c-a)≠w:=mt (flip a).mp zero
    have ne:a≠c-a := by
      intro eq
      have dbl:π a+π a=w+w:=by rw [←map_add,center,←(sub_eq_iff_eq_add.mp eq.symm)]
      exact zero (di dbl)
    have neq:=idx.injective.ne ne
    rcases lt_or_gt_of_ne neq with lt|gt
    · simp only [bit,zero,nz,if_false,sub_sub_cancel,lt,if_true,lt_asymm lt,add_zero]
    · simp only [bit,zero,nz,if_false,sub_sub_cancel,gt,if_true,lt_asymm gt,zero_add]
  have pairs:(∑ a∈A,(if π a=w then (0:ℤ) else 1))=2*∑ a∈A,bit a := by
    simp_rw [←pair];rw [sum_add_distrib,Green33TwelveGap.reflected_sum_eq A c stable bit,two_mul]
  have counts:(pop A π w 0:ℤ)+(∑ a∈A,(if π a=w then (0:ℤ) else 1))=A.card := by
    simp only [pop,sub_eq_zero,card_eq_sum_ones,Nat.cast_sum,Nat.cast_one,sum_filter,←sum_add_distrib]
    trans ∑ _a∈A,(1:ℤ)
    · apply sum_congr rfl;intro a _;split <;> simp
    · simp
  have inv:=congrArg Complex.re (centered_inversion A π w 0)
  simp at inv
  refine ⟨(2*d+1:ℤ)*pop A π w 0-∑ a∈A,bit a,?_⟩
  rw [pairs] at counts
  rw [size] at inv
  have cr:((pop A π w 0:ℕ):ℝ)+2*∑ a∈A,(bit a:ℝ)=A.card := by exact_mod_cast counts
  push_cast at *
  linarith only [cr,inv]

#print axioms trace_even
end Green33TraceParity
