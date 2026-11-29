import Green51CubeRootSize

/-! # A clique-size test from one maximum root -/

namespace Green51FibreGraphs
open Finset Green51FibreDefect
open scoped Pointwise Classical
theorem cheap_bound {m:ℕ} {R T:Finset (Cube m)} {C:Finset (Finset (Cube m))}
    (cover:Cover R C) (few:C.card≤R.card) :
    cost T.card C<2^(2*m) := by
  classical
  let q:=2^m
  have sz:Fintype.card (Cube m)=q := by simp [q,Cube,Fintype.card_fun,F]
  have large:T.card≤q := (card_le_univ T).trans_eq sz
  have count:C.card≤q := few.trans ((card_le_univ R).trans_eq sz)
  have pos : 0 < q := pow_pos (by decide) _
  calc
    cost T.card C ≤ ∑ _D∈C,(q-1) := sum_le_sum (fun D mem => by
      have z:=card_pos.mpr (show D.Nonempty from ⟨0,(cover.1 D mem).1⟩);omega)
    _ = C.card*(q-1) := by simp
    _ ≤ q*(q-1) := Nat.mul_le_mul_right _ count
    _ < q*q := Nat.mul_lt_mul_of_pos_left (by omega) pos
    _ = 2^(2*m) := by rw [two_mul,pow_add]

theorem root_size_query (m n k:ℕ) (hm:0 < m) (hn:2*m≤n) (hk:0 < k)
    (R:Finset (Cube m)) (zero:0∈R) :
    (∃ B:Finset (Cube m),B+B⊆R ∧ k≤B.card) ↔
    ∃ A:Finset (Cube n×Cube m),Exact R A ∧ 2^n*(k-1)<A.card := by
  classical
  obtain ⟨T,C,gt,cap,cov,few,_,all⟩:=sharp_cube_maximum m hm R zero
  obtain ⟨A,exactA,size,maximal⟩:=all n ((min_le_left _ _).trans hn)
  have low:cost T.card C<2^n := (cheap_bound (T:=T) cov few).trans_le (Nat.pow_le_pow_right (show 0 < 2 by decide) hn)
  constructor
  · rintro ⟨B,safe,card⟩
    obtain ⟨S,good,large,_⟩:=normalize zero safe
    have le:=Nat.mul_le_mul_left (2^n) (card.trans (large.trans (cap _ good)))
    refine ⟨A,exactA,?_⟩
    have diff:2^n*(k-1)+2^n=2^n*k := by rw [← Nat.mul_succ];congr 1;omega
    omega
  · rintro ⟨U,exactU,hit⟩
    refine ⟨T,gt.2,?_⟩
    by_contra! small
    have le:=Nat.mul_le_mul_left (2^n) (show T.card≤k-1 by omega)
    have top:=maximal _ exactU
    omega
end Green51FibreGraphs

#print axioms Green51FibreGraphs.cheap_bound
#print axioms Green51FibreGraphs.root_size_query
