import Green33IntervalSignatureCount

/-! Colour a partition arm by its least positive difference in a fixed window. -/
open Finset
namespace Green33IntervalBoundary
open Green33IntervalBlocks
variable {N : ℕ} [NeZero N]

/-- Short forward differences have a fixed orientation throughout the group. -/
def hasGap (A : Finset (ZMod N)) (d : ℕ) : Prop := ∃ x∈A,x+(d:ZMod N)∈A

theorem cell_digit {L : ℕ} (short : L≤N) (a x : ZMod N) :
    x∈cell a 1 L ↔ (x-a).val<L := by
  constructor
  · intro hit
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hit
    have lo := mem_range.mp hj
    simpa [nsmul_eq_mul,ZMod.val_natCast_of_lt (lo.trans_le short)] using lo
  · intro lo
    exact mem_image.mpr ⟨(x-a).val,mem_range.mpr lo,by simp [nsmul_eq_mul]⟩

omit [NeZero N] in
/-- Two factors with a common nonzero forward difference give two different
ordered inputs for the same sum. -/
theorem disjoint_differences (A B : Finset (ZMod N)) (unique : Set.InjOn (fun p : ZMod N×ZMod N => p.1+p.2) ((A ×ˢ B : Finset (ZMod N×ZMod N)):Set (ZMod N×ZMod N)))
    {d : ℕ} (pos : 0<d) (short : d<N) : hasGap A d → ¬hasGap B d := by
  rintro ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
  have eq := @unique (a+(d:ZMod N),b) (mem_product.mpr ⟨ha',hb⟩ : (a+(d:ZMod N),b)∈A ×ˢ B)
    (a,b+(d:ZMod N)) (mem_product.mpr ⟨ha,hb'⟩ : (a,b+(d:ZMod N))∈A ×ˢ B) (by change (a+(d:ZMod N))+b=a+(b+d); abel)
  have same : (d:ZMod N)=0 := add_left_cancel ((congrArg Prod.fst eq).trans (add_zero a).symm)
  have v := congrArg ZMod.val same
  simp [ZMod.val_natCast_of_lt short] at v
  omega

private def eligibleGap (A : Finset (ZMod N)) (h d : ℕ) := 0<d ∧ d≤h+1 ∧ d<N ∧ hasGap A d

/-- The least positive short difference of an arm, or zero if none occurs. -/
noncomputable def gapTag (A : Finset (ZMod N)) (h : ℕ) : Fin (h+2) := by
  classical
  exact if e : ∃ d,eligibleGap A h d then
    ⟨Nat.find e,by have := (Nat.find_spec e).2.1; omega⟩ else 0

omit [NeZero N] in
private theorem tag_spec (A : Finset (ZMod N)) (h : ℕ) (e : ∃ d,eligibleGap A h d) :
    eligibleGap A h (gapTag A h).val := by
  classical
  simpa only [gapTag,dif_pos e] using Nat.find_spec e

omit [NeZero N] in
/-- One shared short difference contradicts injectivity of the rectangle. -/
theorem gapTag_ne (A B : Finset (ZMod N)) (h : ℕ)
    (inj : Set.InjOn (fun p : ZMod N×ZMod N => p.1+p.2) ((A ×ˢ B : Finset (ZMod N×ZMod N)):Set (ZMod N×ZMod N)))
    (found : ∃ d,0<d ∧ d≤h+1 ∧ d<N ∧ (hasGap A d ∨ hasGap B d)) :
    gapTag A h≠gapTag B h := by
  classical
  obtain ⟨d,pos,small,ok,ha|hb⟩ := found
  · have ap := tag_spec A h ⟨d,pos,small,ok,ha⟩
    intro eq
    by_cases be : ∃ d,eligibleGap B h d
    · have bp := tag_spec B h be
      rw [←eq] at bp
      exact disjoint_differences A B inj ap.1 ap.2.2.1 ap.2.2.2 bp.2.2.2
    · have a : 0<(gapTag A h).val := ap.1
      have z : gapTag B h=0 := by simp only [gapTag,dif_neg be]
      rw [eq,z] at a
      exact (Nat.lt_irrefl 0) a
  · have bp := tag_spec B h ⟨d,pos,small,ok,hb⟩
    intro eq
    by_cases ae : ∃ d,eligibleGap A h d
    · have ap := tag_spec A h ae
      rw [eq] at ap
      exact disjoint_differences A B inj bp.1 bp.2.2.1 ap.2.2.2 bp.2.2.2
    · have b : 0<(gapTag B h).val := bp.1
      have z : gapTag A h=0 := by simp only [gapTag,dif_neg ae]
      rw [←eq,z] at b
      exact (Nat.lt_irrefl 0) b

#print axioms hasGap
#print axioms cell_digit
#print axioms disjoint_differences
#print axioms gapTag
#print axioms gapTag_ne
end Green33IntervalBoundary
