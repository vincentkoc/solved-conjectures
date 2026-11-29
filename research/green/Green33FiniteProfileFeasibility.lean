import Green33OrdinaryRowCapacity

/-! A half label per quotient class absorbs every equal-summand correction.
After division by the square root of the fiber order, these weights satisfy
the ordered capacities of any ordinary two-basis. -/
namespace Green33ForcedCycles
open Finset Green33ForcedLift Green33CycleProfiles
open scoped Pointwise
variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype I] [DecidableEq I] {M : ℕ+}

omit [DecidableEq I] in
theorem corrected_capacity (π : G →+ ZMod M) (A : Finset G) (full : A+A=univ)
    (label : I → ZMod M) (support : ∀ a∈A, ∃ i,label i=π a) (z : ZMod M) :
    let f (i:I) : ℝ := (part π A (label i)).card
    2*((part π univ z).card:ℝ) ≤ ∑ p∈sumRows label z,(f p.1+1/2)*(f p.2+1/2) := by
  classical
  let f (i:I) := (part π A (label i)).card
  let R := sumRows label z
  let V := (A×ˢA).filter fun p=>π (p.1+p.2)=z
  let D := A.filter fun x=>π (x+x)=z
  let C (p:I×I) := part π A (label p.1) ×ˢ part π A (label p.2)
  have pairs : V.card ≤ ∑ p∈R,f p.1*f p.2 := by
    have sub : V⊆R.biUnion C := by
      rintro ⟨x,y⟩ h
      obtain ⟨hxy,hz⟩ := mem_filter.mp h
      obtain ⟨ha,hb⟩ := mem_product.mp hxy
      obtain ⟨i,hi⟩ := support _ ha
      obtain ⟨j,hj⟩ := support _ hb
      have row : (i,j)∈R := mem_filter.mpr ⟨mem_univ _,by simpa only [hi,hj,map_add] using hz⟩
      exact mem_biUnion.mpr ⟨(i,j),row,mem_product.mpr ⟨mem_filter.mpr ⟨ha,hi.symm⟩,mem_filter.mpr ⟨hb,hj.symm⟩⟩⟩
    simpa only [C,card_product,f] using (card_le_card sub).trans card_biUnion_le
  have charge (get : I×I→I) (diag : ∀ i,get (i,i)=i) : D.card ≤ ∑ p∈R,f (get p) := by
    have sub : D⊆R.biUnion (fun p => part π A (label (get p))) := by
      intro x hx
      obtain ⟨ha,hz⟩ := mem_filter.mp hx
      obtain ⟨i,hi⟩ := support x ha
      have row : (i,i)∈R := mem_filter.mpr ⟨mem_univ _,by simpa only [hi,map_add] using hz⟩
      exact mem_biUnion.mpr ⟨(i,i),row,mem_filter.mpr ⟨ha,by rw [diag,hi]⟩⟩
    exact (card_le_card sub).trans card_biUnion_le
  have group : 2*((part π univ z).card:ℝ) ≤ V.card+D.card := by exact_mod_cast group_row_capacity π A full z
  have pairBound : (V.card:ℝ) ≤ ∑ p∈R,(f p.1:ℝ)*f p.2 := by exact_mod_cast pairs
  have left : (D.card:ℝ) ≤ ∑ p∈R,(f p.1:ℝ) := by exact_mod_cast charge Prod.fst (fun _=>rfl)
  have right : (D.card:ℝ) ≤ ∑ p∈R,(f p.2:ℝ) := by exact_mod_cast charge Prod.snd (fun _=>rfl)
  change _ ≤ ∑ p∈R,((f p.1:ℝ)+1/2)*((f p.2:ℝ)+1/2)
  have expand (p:I×I) : ((f p.1:ℝ)+1/2)*((f p.2:ℝ)+1/2) =
      ((f p.1:ℝ)*f p.2+((f p.1:ℝ)+f p.2)/2)+1/4 := by ring
  simp only [expand,sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul]
  linarith only [group,pairBound,left,right,Nat.cast_nonneg (α:=ℝ) R.card]

theorem ordinary_profile (π : G →+ ZMod M) (A : Finset G) (full : A+A=univ)
    (label : I → ZMod M) (support : ∀ a∈A, ∃ i,label i=π a)
    (n : ℕ) (pos : 0<n) (uniform : ∀ z,n ≤ (part π univ z).card) :
    Feasible (sumRows label) (fun i => (((part π A (label i)).card:ℝ)+1/2)/Real.sqrt n) := by
  have np : (0:ℝ)<n := by exact_mod_cast pos
  refine ⟨fun i=>by positivity,fun z=>?_⟩
  let w (i:I) : ℝ := (part π A (label i)).card+1/2
  have sq := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have h : 2*(n:ℝ) ≤ ∑ p∈sumRows label z,w p.1*w p.2 := by
    have cap := corrected_capacity π A full label support z
    have below : (n:ℝ) ≤ (part π univ z).card := by exact_mod_cast uniform z
    exact (mul_le_mul_of_nonneg_left below (by norm_num)).trans cap
  change 2 ≤ ∑ p∈sumRows label z,(w p.1/Real.sqrt n)*(w p.2/Real.sqrt n)
  simpa only [div_mul_div_comm,sq,← sum_div] using ((le_div_iff₀ np).mpr h)

theorem profile_lower (π : G →+ ZMod M) (A : Finset G) (full : A+A=univ)
    (label : I → ZMod M) (inj : Function.Injective label) (support : ∀ a∈A, ∃ i,label i=π a)
    (n : ℕ) (pos : 0<n) (uniform : ∀ z,n ≤ (part π univ z).card)
    (c : ℝ) (bound : ∀ w:I→ℝ,Feasible (sumRows label) w → c≤∑ i,w i) :
    c*Real.sqrt n ≤ A.card+(Fintype.card I:ℝ)/2 := by
  let f (i:I) : ℝ := (part π A (label i)).card
  have cap : ∑ i,f i ≤ A.card := by
    dsimp only [f]
    exact_mod_cast part_subsum π A label inj
  have lower := bound _ (ordinary_profile π A full label support n pos uniform)
  change c ≤ ∑ i,(f i+1/2)/Real.sqrt n at lower
  rw [← sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at lower
  have result := (le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast pos))).mp lower
  linarith only [result,cap]

#print axioms profile_lower
#print axioms corrected_capacity
#print axioms ordinary_profile
end Green33ForcedCycles
