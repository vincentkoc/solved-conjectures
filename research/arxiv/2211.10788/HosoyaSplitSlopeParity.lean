import HosoyaOddQuarticSlopeSigns

/-! The three splitting characters force both affine translations to be even. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Polynomial DicksonModels Erdos478.FrobeniusCounts
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def splitSlope {n : ℕ} (h4 : 4∣n) (h5 : 5∣n) (h11 : 11∣n) (u : (ZMod n)ˣ) : Prop :=
  unitAt h4 u=1 ∧ Layer.cycloChar h5 u=1 ∧ Layer.cycloChar h11 u=1

theorem splitSlope_one {n : ℕ} (h4 : 4∣n) (h5 : 5∣n) (h11 : 11∣n) :
    splitSlope h4 h5 h11 1 := by simp [splitSlope,unitAt,Layer.cycloChar]

variable {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ} [NeZero n] (L : Layer K n)
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

theorem Layer.split_offsets (h4 : 4∣n) (h5 : 5∣n) (h11 : 11∣n) (g : Aut K)
    (good : splitSlope h4 h5 h11 (L.action g).slope) :
    let h2 := dvd_trans (by decide : 2∣4) h4
    let M := (L.action g).reduce h2
    M.source=0 ∧ M.target=0 := by
  obtain ⟨four,five,eleven⟩ := good
  let h2 := dvd_trans (by decide : 2∣4) h4
  let Q := L.atDivisor (Nat.div_mul_cancel h4)
  let i := Q.z
  have hi : i^2= -1 := by
    have root := Q.primitive
    exact (sq_eq_one_iff.mp (show (i^2)^2=1 by simpa only [←pow_mul] using root.pow_eq_one)).resolve_left
      (root.pow_ne_one_of_pos_of_lt (by decide : 2≠0) (by decide : 2<4))
  obtain ⟨u,ex⟩ := L.exponent g
  have dg : g L.disc=L.disc := by simpa [five] using L.disc_slope h5 g
  have se := L.slope_fixed ex dg
  rw [se] at four
  have gi : g i=i := by
    have e := L.lower_exponent h4 ex
    simpa [four,i,Q,show (1:ZMod 4).val=1 by decide] using e
  let v := elevenRoot L i h11
  have vsq : v^2=11 := elevenRoot_sq L i hi h11
  have gv : g v=v := by
    have e := L.eleven_character h5 h11 g
    simp [v,elevenRoot,map_mul,e,gi,five,eleven]
  let low := L.atDivisor (Nat.div_mul_cancel h2)
  have signfixed {x y : K} (eq : x^2=y^2) (gy : g y=y) : g x=x := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with eq|eq <;> simp [eq,gy]
  have move (b : Bool) : g (low.node b 0)=low.node b 0 := by
    have root := low.node_root b 0
    cases b
    · apply signfixed (y:=i) _ gi
      rw [hi]
      norm_num [model,dickson_two,IsRoot] at root
      linear_combination root
    · apply signfixed (y:=7*v) _ (by rw [map_mul,map_ofNat,gv])
      rw [mul_pow,vsq]
      norm_num [model,dickson_two,IsRoot] at root
      linear_combination root
  have off (b : Bool) : ((L.action g).reduce h2).apply b 0=0 := by
    rw [←L.action_reduce (Nat.div_mul_cancel h2) h2]
    exact low.node_injective b ((low.action_spec g b 0).symm.trans (move b))
  exact ⟨by simpa [Motion.apply] using off false,by simpa [Motion.apply] using off true⟩

#print axioms Layer.split_offsets
end
end Arxiv.«2211.10788».OddHosoyaAction
