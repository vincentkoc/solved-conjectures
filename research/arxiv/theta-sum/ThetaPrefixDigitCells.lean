import ThetaPrefixAlphabetLoss

/-! The two oriented Möbius branches take open intervals to open intervals, with unique digits. -/
noncomputable section
open Set
namespace Arxiv.«2501.03234».ThetaPrefixDigitCells
open ThetaPrefixCellIntegral

structure Cell where
  lo : ℝ
  hi : ℝ
  bottom : 0 ≤ lo
  ordered : lo < hi
  top : hi ≤ 1

def whole : Cell := ⟨0,1,le_rfl,zero_lt_one,le_rfl⟩
def Cell.inside (I : Cell) := Ioo I.lo I.hi

lemma Cell.unit {I : Cell} {x : ℝ} (hx : x ∈ I.inside) : x ∈ Ioo (0 : ℝ) 1 :=
  ⟨I.bottom.trans_lt hx.1,hx.2.trans_le I.top⟩

abbrev Digit (K : ℕ) := Fin K × Bool

def point {K : ℕ} (d : Digit K) := if d.2 then inc d.1 else dec d.1

private lemma inc_strict (i : ℕ) {a b : ℝ} (h : a < b) (hb : b ≤ 1) : inc i a < inc i b := by
  have hn := Nat.cast_nonneg (α := ℝ) i
  exact (inv_lt_inv₀ (by linarith) (by linarith)).mpr (by linarith)

private lemma dec_strict (i : ℕ) {a b : ℝ} (h : a < b) (ha : 0 ≤ a) : dec i b < dec i a := by
  have hn := Nat.cast_nonneg (α := ℝ) i
  exact (inv_lt_inv₀ (by linarith) (by linarith)).mpr (by linarith)

def branch {K : ℕ} (d : Digit K) (I : Cell) : Cell :=
  if d.2 then
    ⟨inc d.1 I.lo,inc d.1 I.hi,(inc_mem _ ⟨I.bottom,I.ordered.le.trans I.top⟩).1,
      inc_strict _ I.ordered I.top,(inc_mem _ ⟨I.bottom.trans I.ordered.le,I.top⟩).2⟩
  else
    ⟨dec d.1 I.hi,dec d.1 I.lo,(dec_mem _ ⟨I.bottom.trans I.ordered.le,I.top⟩).1,
      dec_strict _ I.ordered I.bottom,(dec_mem _ ⟨I.bottom,I.ordered.le.trans I.top⟩).2⟩

theorem represents {K : ℕ} (d : Digit K) (I : Cell) {y : ℝ} :
    y ∈ (branch d I).inside ↔ ∃ x ∈ I.inside, point d x = y := by
  rcases d with ⟨i,b⟩
  let c : ℝ := 2*((i : ℝ)+1)
  have hc : 2 ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have ha := I.bottom
  have hb := I.top
  have hab := I.ordered
  cases b
  · change y ∈ Ioo (c+I.hi)⁻¹ (c+I.lo)⁻¹ ↔ ∃ x ∈ I.inside, (c+x)⁻¹ = y
    constructor
    · intro hy
      have hpos : 0 < y := lt_trans (inv_pos.mpr (by linarith)) hy.1
      refine ⟨y⁻¹-c,⟨?_,?_⟩,?_⟩
      · have h := (inv_lt_inv₀ (inv_pos.mpr (show 0 < c+I.lo by linarith)) hpos).mpr hy.2
        rw [inv_inv] at h
        linarith
      · have h := (inv_lt_inv₀ hpos (inv_pos.mpr (show 0 < c+I.hi by linarith))).mpr hy.1
        rw [inv_inv] at h
        linarith
      · rw [add_sub_cancel,inv_inv]
    · rintro ⟨x,hx,rfl⟩
      exact ⟨dec_strict _ hx.2 (ha.trans hx.1.le),dec_strict _ hx.1 ha⟩
  · change y ∈ Ioo (c-I.lo)⁻¹ (c-I.hi)⁻¹ ↔ ∃ x ∈ I.inside, (c-x)⁻¹ = y
    constructor
    · intro hy
      have hpos : 0 < y := lt_trans (inv_pos.mpr (by linarith)) hy.1
      refine ⟨c-y⁻¹,⟨?_,?_⟩,?_⟩
      · have h := (inv_lt_inv₀ hpos (inv_pos.mpr (show 0 < c-I.lo by linarith))).mpr hy.1
        rw [inv_inv] at h
        linarith
      · have h := (inv_lt_inv₀ (inv_pos.mpr (show 0 < c-I.hi by linarith)) hpos).mpr hy.2
        rw [inv_inv] at h
        linarith
      · rw [sub_sub_cancel,inv_inv]
    · rintro ⟨x,hx,rfl⟩
      exact ⟨inc_strict _ hx.1 (hx.2.le.trans hb),inc_strict _ hx.2 hb⟩

def digitCode {K : ℕ} (d : Digit K) : ℕ := 2*d.1.val + if d.2 then 1 else 2

private lemma code_injective {K : ℕ} : Function.Injective (digitCode (K := K)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c <;> simp [digitCode] at h ⊢ <;> omega

theorem decode {K : ℕ} (d : Digit K) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ⌊(point d x)⁻¹⌋₊ = digitCode d := by
  rcases d with ⟨i,b⟩
  cases b <;> simp only [point,digitCode,dec,inc,Bool.false_eq_true,if_false,if_true,inv_inv]
  all_goals
    apply (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) i.val,hx.1,hx.2])).mpr
    constructor <;> push_cast <;> linarith [hx.1,hx.2]

theorem unique_branch {K : ℕ} {d e : Digit K} {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (h : point d x = point e y) :
    d = e ∧ x = y := by
  have he := code_injective ((decode d hx).symm.trans ((congrArg (fun z : ℝ => ⌊z⁻¹⌋₊) h).trans (decode e hy)))
  subst e
  refine ⟨rfl,?_⟩
  rcases d with ⟨i,b⟩
  cases b <;> simpa [point,inc,dec] using h

#print axioms represents
#print axioms unique_branch

end Arxiv.«2501.03234».ThetaPrefixDigitCells
