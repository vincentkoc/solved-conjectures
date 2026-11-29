import Green33IntervalBoundaryGaps

/-! Count outside inputs forced by pairs of distinct early targets. -/
open Finset
namespace Green33IntervalBoundary

/-- Orient each unordered pair toward an outside input. Distinct rows and
columns let us recover the original pair from that input. -/
theorem crossing_count {I α β : Type*} [Fintype I] [LinearOrder I] [DecidableEq α] [DecidableEq β]
    (a : I→α) (b : I→β) (ai : Function.Injective a) (bi : Function.Injective b)
    (outside : Finset (α×β)) (cross : ∀ i j, i < j → (a i,b j)∈outside ∨ (a j,b i)∈outside) :
    (Fintype.card I).choose 2≤outside.card := by
  classical
  let U := ((univ:Finset I) ×ˢ univ).filter (fun ij => ij.1 < ij.2)
  let orient (p : U) : I×I := if (a p.val.1,b p.val.2)∈outside then p.val else p.val.swap
  have mem (p : U) : (a (orient p).1,b (orient p).2)∈outside := by
    dsimp [orient]
    split_ifs with ok
    · exact ok
    · exact (cross _ _ (mem_filter.mp p.property).2).resolve_left ok
  let code (p : U) : outside := ⟨_,mem p⟩
  have back (p : U) : (min (orient p).1 (orient p).2,max (orient p).1 (orient p).2)=p.val := by
    have lt := (mem_filter.mp p.property).2
    dsimp [orient]
    split_ifs <;> simp [min_eq_left lt.le,min_eq_right lt.le,max_eq_left lt.le,max_eq_right lt.le]
  have inj : Function.Injective code := by
    intro p q eq
    have first := ai (congrArg (fun z : outside => z.val.1) eq)
    have second := bi (congrArg (fun z : outside => z.val.2) eq)
    apply Subtype.ext
    rw [←back p,←back q]
    change (orient p).1=(orient q).1 at first
    change (orient p).2=(orient q).2 at second
    rw [first,second]
  simpa only [Fintype.card_coe,U,card_product_filter_lt,card_univ] using Fintype.card_le_of_injective code inj

variable {N : ℕ} [NeZero N]
open Green33IntervalBlocks

/-- The nonnegative cyclic offset from the left endpoint. -/
def offset (z x : ZMod N) := (x-z).val

omit [NeZero N] in
/-- Two coordinates in a common short window yield a difference bounded by its length. -/
theorem close_offset (F : Finset (ZMod N)) {a b : ZMod N} (ha : a∈F) (hb : b∈F)
    {r s m : ℕ} (rlo : r < m) (slo : s < m) (short : m≤N) (ne : a≠b)
    (eq : b-a=(s:ZMod N)-r) : ∃ d,0 < d ∧ d < m ∧ d < N ∧ hasGap F d := by
  rcases le_or_gt r s with h|h
  · have diff : r≠s := by rintro rfl; simp at eq; exact ne (sub_eq_zero.mp eq).symm
    refine ⟨s-r,by omega,by omega,by omega,a,ha,?_⟩
    have g : a+((s-r:ℕ):ZMod N)=b := by rw [Nat.cast_sub h,←eq]; abel
    rwa [g]
  · refine ⟨r-s,by omega,by omega,by omega,b,hb,?_⟩
    have g : b+((r-s:ℕ):ZMod N)=a := by rw [Nat.cast_sub h.le]; linear_combination (norm := abel) eq
    rwa [g]

/-- Two distinct occupied early targets with both crossed inputs inside the
short outer arc force a short difference in a summand. -/
theorem two_crosses (A B : Finset (ZMod N)) (z : ZMod N) {L m : ℕ} (small : m≤L)
    (short : 2*L≤N+1) {a c b e : ZMod N} (ha : a∈A) (hc : c∈A) (hb : b∈B) (he : e∈B)
    (early : offset z (a+b) < m) (early' : offset z (c+e) < m) (ne : a+b≠c+e)
    (cross : c+b∈cell z 1 L) (cross' : a+e∈cell z 1 L) :
    ∃ d,0 < d ∧ d < m ∧ d < N ∧ (hasGap A d ∨ hasGap B d) := by
  let r := offset z (a+b)
  let s := offset z (c+e)
  let u := offset z (c+b)
  let v := offset z (a+e)
  have Ln : L≤N := by have := NeZero.pos N;omega
  have ul : u < L := (cell_digit Ln _ _).mp cross
  have vl : v < L := (cell_digit Ln _ _).mp cross'
  change r < m at early
  change s < m at early'
  have rr : (r:ZMod N)=a+b-z := ZMod.natCast_zmod_val _
  have ss : (s:ZMod N)=c+e-z := ZMod.natCast_zmod_val _
  have uu : (u:ZMod N)=c+b-z := ZMod.natCast_zmod_val _
  have vv : (v:ZMod N)=a+e-z := ZMod.natCast_zmod_val _
  have modEq : ((u+v:ℕ):ZMod N)=((r+s:ℕ):ZMod N) := by push_cast;rw [uu,vv,rr,ss];abel
  have sumEq := congrArg ZMod.val modEq
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at sumEq
  have op : c-a=(u:ZMod N)-r := by rw [uu,rr];abel
  by_cases ac : a=c
  · have bb : b≠e := by rintro rfl; exact ne (by rw [ac])
    have eq : e-b=(s:ZMod N)-r := by rw [ss,rr,ac];abel
    obtain ⟨d,dp,dm,dn,gap⟩ := close_offset B hb he early early' (small.trans Ln) bb eq
    exact ⟨d,dp,dm,dn,Or.inr gap⟩
  · by_cases ur : u≤r
    · obtain ⟨d,dp,dm,dn,gap⟩ := close_offset A ha hc early (ur.trans_lt early) (small.trans Ln) ac op
      exact ⟨d,dp,dm,dn,Or.inl gap⟩
    · have g : c-a=((u-r:ℕ):ZMod N) := by rw [Nat.cast_sub (by omega : r≤u),←op]
      refine ⟨u-r,by omega,by omega,by omega,Or.inl ⟨a,ha,?_⟩⟩
      have eq : a+((u-r:ℕ):ZMod N)=c := by rw [←g];abel
      rwa [eq]

#print axioms crossing_count
#print axioms offset
#print axioms close_offset
#print axioms two_crosses
end Green33IntervalBoundary
