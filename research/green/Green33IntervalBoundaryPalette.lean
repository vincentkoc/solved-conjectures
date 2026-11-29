import Green33IntervalBoundaryRectify
import Green33IntervalRoundedCells

/-! A uniform short difference survives bounded spill outside the target cell. -/
open Finset
namespace Green33IntervalBoundary
open Green33IntervalBlocks
variable {N : ℕ} [NeZero N]

/-- Ordered inputs whose sum falls outside the designated interval. -/
def outsidePairs (A B I : Finset (ZMod N)) : Finset (ZMod N×ZMod N) :=
  (A ×ˢ B).filter fun p => p.1+p.2∉I

/-- Enough pairs of occupied prefix targets force a short difference even
if the rectangle has outside inputs or repeated sum representations. -/
theorem spill_gap (A B : Finset (ZMod N)) (z : ZMod N) (L m : ℕ)
    (small : m≤L) (short : 2*L≤N+1)
    (force : (outsidePairs A B (cell z 1 L)).card < ((rect A B∩cell z 1 m).card).choose 2) :
    ∃ d,0 < d ∧ d < m ∧ d < N ∧ (hasGap A d ∨ hasGap B d) := by
  classical
  let T := rect A B∩cell z 1 m
  let I := cell z 1 L
  let O := outsidePairs A B I
  let : LinearOrder T := LinearOrder.lift' (Fintype.equivFin T) (Fintype.equivFin T).injective
  have rep (x : T) : ∃ a∈A,∃ b∈B,a+b=x.val := by
    obtain ⟨⟨a,b⟩,ab,eq⟩ := mem_image.mp (mem_inter.mp x.property).1
    exact ⟨a,(mem_product.mp ab).1,b,(mem_product.mp ab).2,eq⟩
  choose a ha b hb sum using rep
  have Ln : L≤N := by have := NeZero.pos N; omega
  have low (x : T) : offset z (a x+b x) < m := by
    rw [sum]
    exact (cell_digit (small.trans Ln) _ _).mp (mem_inter.mp x.property).2
  have inner (x : T) : a x+b x∈I := (cell_digit Ln z _).mpr ((low x).trans_le small)
  by_contra no
  have bad (i j : T) (ne : i≠j) : ¬(a i+b j∈I ∧ a j+b i∈I) := by
    intro both
    have dt : a i+b i≠a j+b j := by simpa only [sum] using (show i.val≠j.val from fun eq => ne (Subtype.ext eq))
    exact no (two_crosses A B z small short (ha i) (ha j) (hb i) (hb j) (low i) (low j) dt both.2 both.1)
  have ai : Function.Injective a := by
    intro i j eq
    by_contra ne
    exact bad i j ne ⟨by rw [eq];exact inner j, by rw [←eq]; exact inner i⟩
  have bi : Function.Injective b := by
    intro i j eq
    by_contra ne
    exact bad i j ne ⟨by rw [←eq]; exact inner i,by rw [eq]; exact inner j⟩
  have crossing (i j : T) (lt : i < j) : (a i,b j)∈O ∨ (a j,b i)∈O := by
    by_cases ij : a i+b j∈I
    · exact Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨ha j,hb i⟩,fun ji => bad i j lt.ne ⟨ij,ji⟩⟩)
    · exact Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨ha i,hb j⟩,ij⟩)
  have lower := crossing_count a b ai bi O crossing
  exact (not_lt_of_ge (by simpa only [Fintype.card_coe,T,I,O] using lower)) force

/-- Missing sites in a prefix are a subset of the missing sites in the cell. -/
theorem prefix_count (A B : Finset (ZMod N)) (z : ZMod N) {L m : ℕ} (small : m≤L) (Ln : L≤N) :
    m ≤ (rect A B∩cell z 1 m).card + (cell z 1 L \ rect A B).card := by
  let R := rect A B
  have sub : cell z 1 m⊆cell z 1 L := by
    intro x hx
    exact (cell_digit Ln _ _).mpr (((cell_digit (small.trans Ln) _ _).mp hx).trans_le small)
  have comp : cell z 1 m \ R⊆cell z 1 L \ R := by
    intro x hx
    exact mem_sdiff.mpr ⟨sub (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have part := card_sdiff_add_card_inter (cell z 1 m) R
  rw [cyclic_cell_card (small.trans Ln),inter_comm] at part
  have := card_le_card comp
  change m≤(R∩cell z 1 m).card+(cell z 1 L \ R).card
  omega

variable {ι : Type*} [DecidableEq ι]

/-- The final strict inequality ensures that the cell contains enough occupied
sites to distinguish a true near-cover from two widely separated cancelling inputs. -/
def spillDirect (A B : Finset (ZMod N)) (h s : ℕ) : Prop :=
  Set.InjOn (fun p : ZMod N×ZMod N => p.1+p.2) ((A ×ˢ B : Finset (ZMod N×ZMod N)):Set (ZMod N×ZMod N)) ∧
  ∃ z L, 2*L≤N+1 ∧ (cell z 1 L \ rect A B).card≤h ∧
    (outsidePairs A B (cell z 1 L)).card ≤ s ∧
    (outsidePairs A B (cell z 1 L)).card < ((rect A B∩cell z 1 L).card).choose 2

theorem spill_tag_separation (A B : Finset (ZMod N)) {h s q : ℕ}
    (enough : s < q.choose 2) (near : spillDirect A B h s) :
    gapTag A (h+q-2)≠gapTag B (h+q-2) := by
  obtain ⟨inj,z,L,short,holes,sp,good⟩ := near
  let m := min L (h+q)
  have lm : m≤L := min_le_left ..
  have ln : L≤N := by have := NeZero.pos N; omega
  have msmall : m≤h+q := min_le_right ..
  have force : (outsidePairs A B (cell z 1 L)).card < ((rect A B∩cell z 1 m).card).choose 2 := by
    rcases le_total L (h+q) with hi|hi
    · simpa [m,min_eq_left hi] using good
    · have coveredPrefix := prefix_count A B z lm ln
      have me : m=h+q := min_eq_right hi
      have size : q≤(rect A B∩cell z 1 m).card := by omega
      exact (sp.trans_lt enough).trans_le (Nat.choose_le_choose 2 size)
  obtain ⟨d,pos,small,dn,delta⟩ := spill_gap A B z L m lm short force
  apply gapTag_ne A B _ inj
  exact ⟨d,pos,by omega,dn,delta⟩

/-- With h missing sites and at most s outside inputs, h+q colours work for
every cell length, where choose(q,2)>s and q≥2. All sums of each qualifying
pair count, including those outside the certifying cell. -/
theorem bounded_spill_palette (A : Finset (ZMod N)) (label : ZMod N→ι) {h s q : ℕ}
    (two : 2≤q) (enough : s < q.choose 2) :
    2*(h+q)*(outputs A label (fun i j => spillDirect (arm A label i) (arm A label j) h s)).card + A.card^2
      ≤ (h+q)*A.card^2 := by
  have eq : h+q-2+2=h+q := by omega
  simpa only [Fintype.card_fin,eq] using
    palette_bound A label (fun i j => spillDirect (arm A label i) (arm A label j) h s)
      (fun i => gapTag (arm A label i) (h+q-2)) (fun i j => spill_tag_separation _ _ enough)

omit [NeZero N] in
/-- Even with repeated sum representations, every attained interior residue
uses a different input from each outside pair. -/
theorem outside_count (A B I : Finset (ZMod N)) :
    (outsidePairs A B I).card+(rect A B∩I).card≤A.card*B.card := by
  classical
  let P := A ×ˢ B
  let f (p : ZMod N×ZMod N) := p.1+p.2
  let good := P.filter (fun p => f p∈I)
  have sub : rect A B∩I⊆good.image f := by
    intro x hx
    obtain ⟨px,xi⟩ := mem_inter.mp hx
    obtain ⟨p,hp,eq⟩ := mem_image.mp px
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,by change p.1+p.2∈I; rw [eq]; exact xi⟩,eq⟩
  have small := (card_le_card sub).trans card_image_le
  have part : good.card+(outsidePairs A B I).card=A.card*B.card :=
    (card_filter_add_card_filter_not (s:=P) (fun p => f p∈I)).trans (card_product A B)
  omega

omit [NeZero N] in
/-- The interior-pair requirement in the spill theorem follows from the
relative efficiency test in the earlier interval-scale result as soon as
the cell contains at least two sites. -/
theorem efficient_pair_count (A B I : Finset (ZMod N)) (large : 2≤I.card) (eff : efficient A B I) :
    (outsidePairs A B I).card < ((rect A B∩I).card).choose 2 := by
  obtain ⟨size,cover⟩ := eff
  have bound := outside_count A B I
  generalize (rect A B∩I).card=k at bound cover ⊢
  cases k with
  | zero => omega
  | succ k =>
    have lo : k≤(k+1).choose 2 := by rw [Nat.choose_succ_succ];simp
    omega

/-- A closed-form admissible choice for the spill parameter. -/
theorem sqrt_spill (s : ℕ) : s < ((2*s).sqrt+2).choose 2 := by
  rw [Nat.choose_two_right]
  have less := Nat.lt_succ_sqrt' (2*s)
  generalize (2*s).sqrt=t at less ⊢
  have prod : 2*s+2≤(t+2)*(t+1) := by nlinarith
  have eq : t+2-1=t+1 := by omega
  rw [eq]
  omega

#print axioms outsidePairs
#print axioms spill_gap
#print axioms prefix_count
#print axioms spillDirect
#print axioms spill_tag_separation
#print axioms bounded_spill_palette
#print axioms outside_count
#print axioms efficient_pair_count
#print axioms sqrt_spill
end Green33IntervalBoundary
