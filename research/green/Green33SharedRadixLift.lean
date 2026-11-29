import Green33AnchoredCyclicLift

/-! Each wide seed label can serve each low progression whose integer
radix is at most its width. The low stride is independent of the seed label. -/
namespace Green33AnchoredRepair
open Finset Green33ApproximateCovers
open scoped Pointwise
variable {M : ℕ+}

theorem weighted_lift {s Q l : ℕ} [NeZero Q] (A L : Finset (ZMod M))
    (hs : s=A.card.factorial*M.val) (width : s*l+1=Q) (b d : ZMod M→ℕ)
    (base : ∀ a∈A,1≤b a) (positive : ∀ u∈L,0<d u)
    (cover : ∀ z∉strictSums A,∃ a∈A,∃ u∈L,a+u=z ∧ d u≤b a) :
    ∃ N:ℕ+, N.val=Q^2*M.val ∧ ∃ B:Finset (ZMod N),B+B=univ ∧
      B.card≤A.card*s+(∑ a∈A,b a)*Q+∑ u∈L,(Q/d u+1) := by
  let length (a:ZMod M):=s+b a*Q
  let radix (u:ZMod M):=d u*Q
  let stride (u:ZMod M):ZMod (Q^2):=(s:ZMod (Q^2))*((d u:ZMod (Q^2))*Q)
  have wide (a:ZMod M) (ha:a∈A) : s+Q≤length a:=by
    dsimp only [length]
    exact Nat.add_le_add_left (by simpa only [one_mul] using Nat.mul_le_mul_right Q (base a ha)) s
  have repair (z:ZMod M) (hz:z∉strictSums A) : ∃ a∈A,∃ u∈L,
      a+u=z ∧ 0<radix u ∧ radix u≤length a ∧ stride u=weight s Q (index A a)*(radix u:ZMod (Q^2)) := by
    obtain ⟨a,ha,u,hu,e,h⟩:=cover z hz
    exact ⟨a,ha,u,hu,e,Nat.mul_pos (positive u hu) (NeZero.pos Q),
      (Nat.mul_le_mul_right _ h).trans (Nat.le_add_left ..),(common_radix s Q (d u) (index A a)).symm⟩
  obtain ⟨N,order,B,full,bound⟩:=cyclic_lift A L hs width length radix stride wide repair
  have div (u:ZMod M) : Q^2/radix u=Q/d u := by
    change Q^2/(d u*Q)=Q/d u
    rw [pow_two,Nat.mul_div_mul_right _ _ (NeZero.pos Q)]
  simp only [length,sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul,div] at bound
  refine ⟨N,order,B,full,?_⟩
  simpa [sum_add_distrib] using bound

#print axioms weighted_lift
end Green33AnchoredRepair
