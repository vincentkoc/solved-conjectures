import Green76ClippedNetSlabs

/-! Worst-case auxiliary-point costs add under separated union. -/

namespace Green76SeparatedNetProfiles

open Finset Green76 Green76TranslatedRectangleNets

/-- A size-`n` input forcing charged net cost at least `l`. -/
def Forces (k c n l : ℕ) : Prop :=
  ∃ A : Finset Point, A.card=n ∧ ∀ B, HitsRichRectangles k A B → l ≤ cost c A B

theorem free (k c n : ℕ) : Forces k c n 0 := by
  obtain ⟨A,h⟩ := Finset.exists_card_eq (α := Point) n
  exact ⟨A,h,fun _ _ => Nat.zero_le _⟩

theorem radius (A : Finset Point) : ∃ r : ℝ, ∀ x ∈ A, |x.1| ≤ r := by
  refine ⟨∑ y ∈ A, |y.1|,?_⟩
  intro x hx
  exact single_le_sum (fun j _ => abs_nonneg j.1) hx

/-- Inputs witnessing two costs can occupy disjoint half-planes. Every
global net pays both local costs, even when it contains arbitrary new points. -/
theorem combine {k c n m l s : ℕ} (one : Forces k c n l) (two : Forces k c m s) :
    Forces k c (n+m) (l+s) := by
  classical
  obtain ⟨A,cardA,costA⟩ := one
  obtain ⟨D,cardD,costD⟩ := two
  obtain ⟨a,ha⟩ := radius A
  obtain ⟨d,hd⟩ := radius D
  let u : Point := (-a-1,0)
  let v : Point := (d+1,0)
  let L := shift u A
  let R := shift v D
  have left (x) (hx : x ∈ L) : x.1 ≤ -1 := by
    obtain ⟨z,hz,rfl⟩ := mem_shift.mp hx
    have lim := (abs_le.mp (ha z hz)).2
    change z.1+(-a-1) ≤ -1
    linarith
  have right (x) (hx : x ∈ R) : 1 ≤ x.1 := by
    obtain ⟨z,hz,rfl⟩ := mem_shift.mp hx
    have lim := (abs_le.mp (hd z hz)).1
    change 1 ≤ z.1+(d+1)
    linarith
  have disj : Disjoint L R := disjoint_left.mpr (by intro z l r; linarith [left z l,right z r])
  refine ⟨L ∪ R,?_,?_⟩
  · rw [card_union_of_disjoint disj,card_shift,card_shift,cardA,cardD]
  · intro B hit
    have low := lower_shift u costA _ (Green76ClippedNetSlabs.negative subset_union_left left hit)
    have high := lower_shift v costD _ (Green76ClippedNetSlabs.positive subset_union_right right hit)
    exact (Nat.add_le_add low high).trans_eq (Green76ClippedNetSlabs.split c L R B left right)

/-- Repetition with a disjoint remainder reaches every prescribed cardinality. -/
theorem replicate {k c m s : ℕ} (seed : Forces k c m s) (n : ℕ) :
    Forces k c n (n/m*s) := by
  have many (t : ℕ) : Forces k c (t*m) (t*s) := by
    induction t with
    | zero => simpa using free k c 0
    | succ t ih => simpa [Nat.succ_mul] using combine ih seed
  have h := combine (many (n/m)) (free k c (n%m))
  have decomp : n / m * m + n % m = n := by rw [Nat.mul_comm, Nat.div_add_mod]
  simpa only [decomp,Nat.add_zero] using h

end Green76SeparatedNetProfiles

#print axioms Green76SeparatedNetProfiles.Forces
#print axioms Green76SeparatedNetProfiles.free
#print axioms Green76SeparatedNetProfiles.radius
#print axioms Green76SeparatedNetProfiles.combine
#print axioms Green76SeparatedNetProfiles.replicate
