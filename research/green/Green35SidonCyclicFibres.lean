import Green35SidonCyclicDigits
import Green33Multiplicity

/-! Exact ordered sum counts after inserting a free middle digit in a prime plane. -/
namespace Green35SidonCyclic
open Finset Green33Multiplicity

variable {p s : ℕ} [NeZero p] [NeZero s]

def lift (s : ℕ) [NeZero s] (A : Finset (ZMod p×ZMod p)) : Finset (ZMod (p*s*p)) :=
  (A ×ˢ (univ : Finset (Fin s))).map (digits p s).toEmbedding

theorem mem_lift (A : Finset (ZMod p×ZMod p)) (w : ZMod p×ZMod p) (j : Fin s) :
    digits p s (w,j)∈lift s A ↔ w∈A := by
  change (digits p s).toEmbedding (w,j)∈_ ↔ _
  simp [lift]

theorem card_lift (A : Finset (ZMod p×ZMod p)) :
    (lift s A).card=A.card*s := by simp [lift]

/-- The first endpoint parametrizes the Cartesian-product fibre used in Green 33. -/
theorem reps_eq_first {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (z : G) :
    reps A z=(A.filter (fun x => z-x∈A)).card := by
  apply card_nbij' Prod.fst (fun x => (x,z-x))
  · rintro ⟨x,y⟩ h
    obtain ⟨xy,sum⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp xy
    have eq : z-x=y := by rw [←sum];abel
    exact mem_filter.mpr ⟨hx,eq ▸ hy⟩
  · intro x h
    obtain ⟨hx,hz⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hz⟩,by change x+(z-x)=z;abel⟩
  · rintro ⟨x,y⟩ h
    have sum := (mem_filter.mp h).2
    have eq : z-x=y := by rw [←sum];abel
    exact congrArg (fun v => (x,v)) eq
  · intro x _;rfl

private def slice (A : Finset (ZMod p×ZMod p)) (a b : ZMod p) (c j : Fin s) : Finset (ZMod p×ZMod p) :=
  A.filter fun w => (a-w.1,b-w.2-(borrow c.val j.val (borrow a.val w.1.val 0):ℕ))∈A

private theorem sum_slices (A : Finset (ZMod p×ZMod p)) (a b : ZMod p) (c : Fin s) :
    reps (lift s A) (digits p s ((a,b),c))=∑ j : Fin s,(slice A a b c j).card := by
  classical
  rw [reps_eq_first,card_filter]
  change (∑ z ∈ (A ×ˢ (univ : Finset (Fin s))).map (digits p s).toEmbedding,
    if digits p s ((a,b),c)-z∈lift s A then 1 else 0)=_
  rw [sum_map,sum_product,sum_comm]
  apply sum_congr rfl;intro j _
  rw [slice,card_filter]
  apply sum_congr rfl;rintro ⟨x,y⟩ _
  simp only [Equiv.toEmbedding_apply,digits_sub,mem_lift]

/-- At the target middle digit both possible plane fibres contribute. -/
def boundary (A : Finset (ZMod p×ZMod p)) (a b : ZMod p) :=
  (A.filter fun w => w.1.val≤a.val ∧ (a-w.1,b-w.2)∈A).card+
  (A.filter fun w => a.val<w.1.val ∧ (a-w.1,b-w.2-1)∈A).card

omit [NeZero p] [NeZero s] in
private theorem slices (A : Finset (ZMod p×ZMod p)) (a b : ZMod p) (c j : Fin s) :
    (slice A a b c j).card=
      (if j < c then reps A (a,b) else 0)+(if c < j then reps A (a,b-1) else 0)+
      (if j=c then boundary A a b else 0) := by
  classical
  rcases lt_trichotomy j c with lt|rfl|gt
  · have val : j.val<c.val := lt
    have zero (x : ZMod p) : borrow c.val j.val (borrow a.val x.val 0)=0 := by
      have h := borrow_le_one a.val x.val 0
      exact if_neg (by omega)
    simp [lt,lt_asymm lt,lt.ne,slice,zero,reps_eq_first]
    rfl
  · simp only [lt_irrefl,if_false,if_true,zero_add,boundary,slice,card_filter,←sum_add_distrib]
    apply sum_congr rfl;rintro ⟨x,y⟩ _
    by_cases h : x.val≤a.val
    · simp [borrow,h,not_lt.mpr h]
    · simp [borrow,h,lt_of_not_ge h]
  · have val : c.val<j.val := gt
    have one (x : ZMod p) : borrow c.val j.val (borrow a.val x.val 0)=1 := if_pos (by omega)
    simp [gt,lt_asymm gt,gt.ne',slice,one,reps_eq_first]
    apply congrArg card
    apply filter_congr
    rintro ⟨x,y⟩ _
    simp [sub_right_comm]

/-- The middle-digit boundary is exact, including both winding possibilities. -/
theorem lift_reps (A : Finset (ZMod p×ZMod p)) (a b : ZMod p) (c : Fin s) :
    reps (lift s A) (digits p s ((a,b),c)) =
      c.val*reps A (a,b)+(s-1-c.val)*reps A (a,b-1)+boundary A a b := by
  rw [sum_slices]
  simp_rw [slices]
  rw [sum_add_distrib,sum_add_distrib]
  have low : univ.filter (fun j : Fin s => j < c)=Iio c := by ext;simp
  have high : univ.filter (fun j : Fin s => c < j)=Ioi c := by ext;simp
  simp only [←sum_filter,low,high,sum_const,nsmul_eq_mul,Fin.card_Iio,Fin.card_Ioi]
  have single : univ.filter (fun j : Fin s => j=c)={c} := by ext;simp
  simp [single]

omit [NeZero p] in
theorem boundary_le (A : Finset (ZMod p×ZMod p)) (a b : ZMod p) :
    boundary A a b ≤ reps A (a,b)+reps A (a,b-1) := by
  simp only [boundary,reps_eq_first]
  apply Nat.add_le_add <;> apply card_le_card <;> intro w hw
  · exact mem_filter.mpr ⟨(mem_filter.mp hw).1,(mem_filter.mp hw).2.2⟩
  · obtain ⟨inA,_,inc⟩ := mem_filter.mp hw
    apply mem_filter.mpr ⟨inA,?_⟩
    change (a-w.1,b-1-w.2)∈A
    rwa [sub_right_comm]

/-- Cilleruelo–Ruzsa–Vinuesa, Theorem 4.1, for every positive base and width. -/
theorem lift_cap (A : Finset (ZMod p×ZMod p)) {g : ℕ} (cap : ∀ z,reps A z≤g)
    (z : ZMod (p*s*p)) : reps (lift s A) z≤(s+1)*g := by
  obtain ⟨⟨⟨a,b⟩,c⟩,rfl⟩ := (digits p s).surjective z
  rw [lift_reps]
  have mid := (boundary_le A a b).trans (Nat.add_le_add (cap _) (cap _))
  have l := Nat.mul_le_mul_left c.val (cap (a,b))
  have h := Nat.mul_le_mul_left (s-1-c.val) (cap (a,b-1))
  have count : c.val+(s-1-c.val)+2=s+1 := by have := c.isLt;omega
  nlinarith only [l,h,mid,congrArg (·*g) count]

#print axioms mem_lift
#print axioms lift_reps
#print axioms boundary_le
#print axioms lift_cap
#print axioms card_lift
#print axioms reps_eq_first
end Green35SidonCyclic
