import ThetaSmallHardySlope
import ThetaEvenRowTransfer

/-! Odd representatives of small primitive rational slopes and their original Hardy rows. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaExtremeHardyLabels
open ThetaDiagonal (U rep oddReps sign)
open ThetaSmallHardySlope ThetaRationalRows ThetaSignedRowRemainder

variable {p : ℕ} [Fact p.Prime]

def unit (p n : ℕ) [Fact p.Prime] : U p :=
  if h : (n : ZMod p)≠0 then Units.mk0 _ h else 1

lemma unit_coe {n : ℕ} (hn : 0<n) (hl : n<p) : (unit p n : ZMod p)=n := by
  have hz : (n : ZMod p)≠0 := by
    intro h
    have h := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hl,ZMod.val_zero] at h
    omega
  simp [unit,hz]

def slope (p u v : ℕ) [Fact p.Prime] : U p := unit p u/unit p v

def liftOdd (a : U p) : U p := if rep a%2=1 then a else -a
def rowIndex (p : ℕ) [Fact p.Prime] (z : ℕ × ℕ) := p-rep (liftOdd (slope p z.1 z.2))

lemma rep_neg (a : U p) : rep (-a)=p-rep a := by
  let : NeZero (a : ZMod p) := ⟨a.ne_zero⟩
  exact ZMod.val_neg_of_ne_zero (a : ZMod p)

lemma lift_mem (hp : p%2=1) (a : U p) : liftOdd a ∈ oddReps p := by
  apply mem_filter.mpr ⟨mem_univ _,?_⟩
  unfold liftOdd
  split_ifs with h
  · exact h
  · rw [rep_neg]
    have hlt : rep a<p := ZMod.val_lt _
    omega

lemma lift_row (hp : p%2=1) (a : U p) : row (liftOdd a)=sign a*row a := by
  unfold liftOdd ThetaDiagonal.sign
  split_ifs <;> simp [row_neg hp]

lemma source_value (hp : p%2=1) (z : ℕ × ℕ) :
    S' (rowIndex p z) p=sign (slope p z.1 z.2)*row (slope p z.1 z.2) :=
  (row_eq_S' hp (lift_mem hp _)).symm.trans (lift_row hp _)

lemma abs_value (hp : p%2=1) (z : ℕ × ℕ) :
    |(S' (rowIndex p z) p : ℝ)|=|(row (slope p z.1 z.2) : ℝ)| := by
  rw [source_value hp,Int.cast_mul,abs_mul]
  unfold ThetaDiagonal.sign
  split_ifs <;> norm_num

lemma source_mem (hp : p%2=1) (z : ℕ × ℕ) : rowIndex p z ∈ evenRows p := by
  let a := liftOdd (slope p z.1 z.2)
  have he := (mem_filter.mp (lift_mem hp (slope p z.1 z.2))).2
  change rep a%2=1 at he
  have hlt : rep a<p := ZMod.val_lt _
  change p-rep a ∈ (Ico 1 p).filter Even
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,Nat.even_iff.mpr (by omega)⟩

lemma equal_slope (a : U p) {u v : ℕ} (hu : 0<u) (hv : 0<v) (hup : u<p) (hvp : v<p)
    (h : represents a u v) : a=slope p u v ∨ a = -slope p u v := by
  have aux (b : U p) (hb : (b : ZMod p)*v=u) : b=slope p u v := by
    symm
    apply (div_eq_iff_eq_mul).mpr
    apply Units.ext
    change (unit p u : ZMod p)=(b : ZMod p)*(unit p v : ZMod p)
    rw [unit_coe hv hvp,unit_coe hu hup,hb]
  rcases h with h | h
  · exact Or.inl (aux a h)
  · right
    have he := aux (-a) (by change -(a : ZMod p)*v=_;rw [neg_mul,h,neg_neg])
    exact neg_eq_iff_eq_neg.mp he

lemma of_source {h : ℕ} (hp : p%2=1) (hh : h ∈ evenRows p) :
    ∃ u v : ℕ, 0<u ∧ u ≤ p.sqrt ∧ 0<v ∧ v ≤ p.sqrt ∧ u.Coprime v ∧ rowIndex p (u,v)=h := by
  obtain ⟨hI,he⟩ := mem_filter.mp hh
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hI
  let a := unit p (p-h)
  have hsmall : p-h<p := by omega
  have hv : rep a=p-h := by
    change ((unit p (p-h) : ZMod p)).val=_
    rw [unit_coe (by omega) hsmall,ZMod.val_natCast_of_lt hsmall]
  have ha : rep a%2=1 := by
    have h₀ := Nat.even_iff.mp he
    omega
  obtain ⟨u,v,hu,huN,hv₀,hvN,hc,hr⟩ := exists_pair a
  have hNp := Nat.sqrt_lt_self (Fact.out : p.Prime).one_lt
  refine ⟨u,v,hu,huN,hv₀,hvN,hc,?_⟩
  unfold rowIndex
  dsimp only
  rcases equal_slope a hu hv₀ (huN.trans_lt hNp) (hvN.trans_lt hNp) hr with h | h
  · rw [← h,liftOdd,if_pos ha,hv]
    omega
  · have h' : slope p u v = -a := by rw [h,neg_neg]
    have hn : rep (-a)%2≠1 := by rw [rep_neg,hv];have := Nat.even_iff.mp he;omega
    rw [h',liftOdd,if_neg hn,neg_neg,hv]
    omega

#print axioms source_value
#print axioms of_source
end Arxiv.«2501.03234».ThetaExtremeHardyLabels
