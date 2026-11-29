import Green33RuzsaRowCharacters

/-! Each regular point of the Ruzsa graph has about p/4 partners whose mixed
sum requires that point even when its entire reflected graph is available. -/
namespace Green33RuzsaRows
open Finset Polynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime]

noncomputable def partners (w v x : ZMod p) : Finset (ZMod p) :=
  univ.filter fun y => quadraticChar (ZMod p) ((firstPoly w v x).eval y)= -1 ∧
    quadraticChar (ZMod p) ((secondPoly w v x).eval y)= -1 ∧ y≠x

private theorem point_weight (a b : ℤ) (ha : a=0 ∨ a=1 ∨ a= -1)
    (hb : b=0 ∨ b=1 ∨ b= -1) (keep : Prop) [Decidable keep] :
    4*(if a= -1 ∧ b= -1 ∧ keep then 1 else 0) ≤ (1-a)*(1-b) ∧
    (1-a)*(1-b) ≤ 4*(if a= -1 ∧ b= -1 ∧ keep then 1 else 0)+
      2*(if a=0 then 1 else 0)+2*(if b=0 then 1 else 0)+4*(if keep then 0 else 1) := by
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> by_cases keep <;> simp_all

private theorem zero_count (f : (ZMod p)[X]) (nz : f≠0) :
    (univ.filter fun y : ZMod p => quadraticChar (ZMod p) (f.eval y)=0).card≤f.natDegree := by
  have sub : (univ.filter fun y : ZMod p => quadraticChar (ZMod p) (f.eval y)=0)⊆f.roots.toFinset := by
    intro y hy
    exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (quadraticChar_eq_zero_iff.mp (mem_filter.mp hy).2))
  exact (card_le_card sub).trans (f.roots.toFinset_card_le.trans (card_roots' f))

/-- The deviation of four times the regular row count from p is bounded by
160 sqrt(p) plus the contributions of the six roots and the omitted diagonal. -/
theorem partners_count (large : 256≤p) (w v x : ZMod p) (wz : w≠0) (xz : x≠0)
    (xv : x≠v) (good : x^2-v*x+w≠0) :
    |4*((partners w v x).card:ℤ)-p|≤160*(p.sqrt:ℤ)+17 := by
  let P := firstPoly w v x
  let Q := secondPoly w v x
  let A (y : ZMod p) := quadraticChar (ZMod p) (P.eval y)
  let B (y : ZMod p) := quadraticChar (ZMod p) (Q.eval y)
  obtain ⟨hP,hQ,hPQ⟩ := row_character_sums large w v x wz xz xv good
  change |∑ y,A y|≤_ at hP
  change (∑ y,B y)= -1 at hQ
  simp only [eval_mul,map_mul] at hPQ
  change |∑ y,A y*B y|≤_ at hPQ
  have tri (z : ZMod p) : quadraticChar (ZMod p) z=0 ∨ quadraticChar (ZMod p) z=1 ∨
      quadraticChar (ZMod p) z= -1 := by
    by_cases h : z=0
    · simp [h]
    · exact Or.inr (quadraticChar_dichotomy h)
  have pts (y : ZMod p) := point_weight (A y) (B y) (tri _) (tri _) (y≠x)
  have lo := sum_le_sum (s:=univ) (fun y _ => (pts y).1)
  have hi := sum_le_sum (s:=univ) (fun y _ => (pts y).2)
  have mass : (∑ y,(1-A y)*(1-B y))=(p:ℤ)-(∑ y,A y)-(∑ y,B y)+(∑ y,A y*B y) := by
    simp only [sub_mul,mul_sub,one_mul,mul_one,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    ring
  rw [mass] at lo hi
  simp only [ite_not,←mul_sum,sum_add_distrib,sum_boole,filter_eq',mem_univ,if_true,card_singleton,Nat.cast_one] at lo hi
  have q0 : Q.eval 0≠0 := by simp [Q,secondPoly,sub_ne_zero.mpr xv.symm]
  have qn : Q≠0 := fun h => q0 (by simp [h])
  have pn : P≠0 := by
    have odd : ringChar (ZMod p)≠2 := by rw [ringChar.eq (ZMod p) p];omega
    have two : (2:ZMod p)≠0 := Ring.two_ne_zero odd
    have four : (4:ZMod p)≠0 := by simpa only [show (4:ZMod p)=2*2 by ring] using mul_ne_zero two two
    have tail : (firstTail w v x).eval 0≠0 := by simp [firstTail,four,wz,xz]
    exact mul_ne_zero X_ne_zero (fun h => tail (by simp [h]))
  have za := (zero_count P pn).trans (show P.natDegree≤4 by unfold P firstPoly firstTail;compute_degree)
  have zb := (zero_count Q qn).trans (show Q.natDegree≤2 by unfold Q secondPoly;compute_degree)
  have za' : ((univ.filter fun y => A y=0).card:ℤ)≤4 := by exact_mod_cast za
  have zb' : ((univ.filter fun y => B y=0).card:ℤ)≤2 := by exact_mod_cast zb
  change 4*((partners w v x).card:ℤ)≤_ at lo
  change _ ≤ 4*((partners w v x).card:ℤ)+2*((univ.filter fun y => A y=0).card:ℤ)+
    2*((univ.filter fun y => B y=0).card:ℤ)+4*1 at hi
  rw [abs_le] at hP hPQ ⊢
  constructor <;> omega

#print axioms partners_count
end Green33RuzsaRows
