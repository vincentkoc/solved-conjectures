import Green33IntervalCellCut

/-! Counts for pairs of partition arms with different signatures. -/
open Finset
namespace Green33IntervalBlocks
variable {G ι : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq ι]

/-- All labels receiving the same partition index form one arm. -/
def arm (A : Finset G) (label : G→ι) (i : ι) : Finset G := A.filter (fun x => label x=i)

/-- The full output of every arm pair qualifying for the relation, including
outputs outside the cell which certified that pair. -/
noncomputable def outputs (A : Finset G) (label : G→ι) (R : ι→ι→Prop) : Finset G := by
  classical
  exact univ.filter fun x => ∃ i j,R i j ∧ x∈rect (arm A label i) (arm A label j)

theorem mem_outputs (A : Finset G) (label : G→ι) (R : ι→ι→Prop) (x : G) :
    x∈outputs A label R ↔ ∃ i j,R i j ∧ x∈rect (arm A label i) (arm A label j) := by
  classical
  simp [outputs]

/-- The chosen cell can depend on the arm pair. Distinct pairs can qualify on
the same cell or on overlapping translates. -/
def intervalRelation {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (label : G→ι)
    (s : G) (L : ℕ) (i j : ι) : Prop :=
  ∃ a : G,efficient (arm A label i) (arm A label j) (cell a s L)

end Green33IntervalBlocks

/-! A finite palette of separating cuts bounds all attainable sums. -/
open Finset
namespace Green33IntervalBlocks
variable {G ι κ : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private def different (A : Finset G) (c : G→κ) := (A ×ˢ A).filter (fun z => c z.1≠c z.2)

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
/-- Cauchy-Schwarz bounds the number of pairs with different colours. -/
private theorem cross_capacity (A : Finset G) (c : G→κ) :
    Fintype.card κ*(different A c).card + A.card^2 ≤ Fintype.card κ*A.card^2 := by
  classical
  let E := (A ×ˢ A).filter (fun z => c z.1=c z.2)
  let F (i : κ) := A.filter (fun x => c x=i)
  have one (i : κ) : E.filter (fun z => c z.1=i)=F i ×ˢ F i := by
    ext ⟨x,y⟩
    simp only [E,F,mem_filter,mem_product]
    aesop
  have m : E.card=∑ i,(F i).card^2 := by
    have h := card_eq_sum_card_fiberwise (s:=E) (t:=univ) (f:=fun z => c z.1) (fun _ _ => mem_univ _)
    simpa only [one,card_product,pow_two] using h
  have t : A.card=∑ i,(F i).card := card_eq_sum_card_fiberwise (s:=A) (t:=univ) (f:=c) (fun _ _ => mem_univ _)
  have cs : A.card^2≤Fintype.card κ*E.card := by
    rw [t,m]
    simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset κ) (fun _ => (1:ℕ)) (fun i => (F i).card)
  have part : E.card+(different A c).card=A.card^2 := by
    simpa only [E,different,card_product,pow_two] using
      (card_filter_add_card_filter_not (s:=A ×ˢ A) (fun z => c z.1=c z.2))
  calc
    _ ≤ Fintype.card κ*(different A c).card + Fintype.card κ*E.card := Nat.add_le_add_left cs _
    _ = _ := by rw [←Nat.mul_add,Nat.add_comm,part]

omit [Fintype κ] in
/-- An attained sum of different colours has two distinct ordered inputs. -/
private theorem double_outputs (A : Finset G) (label : G→ι) (R : ι→ι→Prop) (c : ι→κ)
    (cut : ∀ i j,R i j → c i≠c j) :
    2*(outputs A label R).card≤(different A (fun x => c (label x))).card := by
  classical
  let T := outputs A label R
  let B := different A (fun x => c (label x))
  have rep (x : T) : ∃ a∈A,∃ b∈A,c (label a)≠c (label b) ∧ a+b=x.val := by
    obtain ⟨i,j,h,z⟩ := (mem_outputs A label R x.val).mp x.property
    obtain ⟨⟨a,b⟩,ab,eq⟩ := mem_image.mp z
    obtain ⟨aa,ai⟩ := mem_filter.mp (mem_product.mp ab).1
    obtain ⟨ba,bj⟩ := mem_filter.mp (mem_product.mp ab).2
    refine ⟨a,aa,b,ba,?_,eq⟩
    simpa only [ai,bj] using cut i j h
  choose a ha b hb diff val using rep
  have ne (x : T) : a x≠b x := fun eq => diff x (congrArg (fun g => c (label g)) eq)
  let enc (z : T×Bool) : B := if z.2 then
      ⟨(a z.1,b z.1),mem_filter.mpr ⟨mem_product.mpr ⟨ha _,hb _⟩,diff _⟩⟩ else
      ⟨(b z.1,a z.1),mem_filter.mpr ⟨mem_product.mpr ⟨hb _,ha _⟩,Ne.symm (diff _)⟩⟩
  have dec (x : T) (s : Bool) : (enc (x,s)).val.1+(enc (x,s)).val.2=x.val := by
    cases s <;> simp [enc,add_comm,val]
  have inj : Function.Injective enc := by
    rintro ⟨x,i⟩ ⟨y,j⟩ eq
    have xy : x=y := Subtype.ext (by simpa only [dec] using congrArg (fun z : B => z.val.1+z.val.2) eq)
    subst y
    have first := congrArg (fun z : B => z.val.1) eq
    cases i <;> cases j
    · rfl
    · exact ((ne x) (by simpa [enc] using first.symm)).elim
    · exact ((ne x) (by simpa [enc] using first)).elim
    · rfl
  simpa [T,B,Nat.mul_comm] using Fintype.card_le_of_injective enc inj

/-- For d signature classes the number H of residues represented by any
separated pair satisfies 2dH + k² ≤ dk². Empty classes are allowed. -/
theorem palette_bound (A : Finset G) (label : G→ι) (R : ι→ι→Prop) (c : ι→κ)
    (cut : ∀ i j,R i j → c i≠c j) :
    2*Fintype.card κ*(outputs A label R).card + A.card^2 ≤ Fintype.card κ*A.card^2 := by
  have h := Nat.mul_le_mul_left (Fintype.card κ) (double_outputs A label R c cut)
  rw [←Nat.mul_assoc,Nat.mul_comm _ 2] at h
  exact (Nat.add_le_add_right h _).trans (cross_capacity A fun x => c (label x))

end Green33IntervalBlocks

#print axioms Green33IntervalBlocks.arm
#print axioms Green33IntervalBlocks.outputs
#print axioms Green33IntervalBlocks.mem_outputs
#print axioms Green33IntervalBlocks.intervalRelation
#print axioms Green33IntervalBlocks.palette_bound
