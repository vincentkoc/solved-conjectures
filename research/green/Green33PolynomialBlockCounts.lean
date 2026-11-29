import Green33PolynomialNodeSeparation

/-! Finite counts for near-integral values of a fixed polynomial phase. -/
namespace Green33PolynomialBudgets
open Finset Polynomial
open scoped Classical

def closeValue (P:ℤ[X]) (T U:ℂ) (δ:ℝ) (n:ℕ):Prop:=
  ∃ z:ℤ,‖(z:ℂ)-(P.eval (n:ℤ):ℤ)*T-U‖<δ

private theorem blocks_of_nodes (P:ℤ[X]) (T U:ℂ) (L:ℕ)
    (separate:∀ S:Finset ℕ,S.card=P.natDegree+1 →
      ∃ δ:ℝ,0<δ ∧ ∀ v:ℕ,¬∀ i∈S,∃ z:ℤ,‖(z:ℂ)-(P.eval ((v:ℤ)+i):ℤ)*T-U‖<δ) :
    ∃ δ:ℝ,0<δ ∧ ∀ v:ℕ,((range L).filter (fun i=>closeValue P T U δ (v+i))).card≤P.natDegree := by
  classical
  let family:=(range L).powersetCard (P.natDegree+1)
  have sep (S:Finset ℕ) (hs:S∈family):=
    separate S (mem_powersetCard.mp hs).2
  let rad (S:Finset ℕ):ℝ:=if hs:S∈family then (sep S hs).choose else 1
  have pos (S:Finset ℕ):0<rad S:=by
    dsimp [rad];split_ifs with hs
    · exact (sep S hs).choose_spec.1
    · norm_num
  obtain ⟨S0,_,least⟩:=exists_min_image (insert ∅ family) rad (insert_nonempty ..)
  refine ⟨rad S0,pos _,fun v=>?_⟩
  by_contra! many
  obtain ⟨S,small,size⟩:=exists_subset_card_eq many
  have hs:S∈family:=mem_powersetCard.mpr ⟨small.trans (filter_subset ..),size⟩
  have below:=least S (mem_insert_of_mem hs)
  change rad S0≤rad S at below
  rw [show rad S=(sep S hs).choose by simp [rad,hs]] at below
  apply (sep S hs).choose_spec.2 v
  intro i hi
  obtain ⟨z,near⟩:=(mem_filter.mp (small hi)).2
  exact ⟨z,by simpa only [Nat.cast_add] using near.trans_le below⟩

/-- Irrational slope alone suffices for every offset. -/
theorem irrational_blocks (P:ℤ[X]) (degree:0<P.natDegree) (T U:ℂ) (rat:¬∃ q:ℚ,T=q) (L:ℕ) :
    ∃ δ:ℝ,0<δ ∧ ∀ v:ℕ,((range L).filter (fun i=>closeValue P T U δ (v+i))).card≤P.natDegree :=
  blocks_of_nodes P T U L (fun S size=>irrational_nodes P degree S size T U rat)

/-- At most deg(P) near-integral samples in any prescribed block width.
The accuracy depends on the width and Fourier parameters alone. -/
theorem block_separation (P:ℤ[X]) (degree:0<P.natDegree) (T U:ℂ)
    (ti:IsIntegral ℤ T) (ui:IsIntegral ℤ (U-1/2)) (L:ℕ) :
    ∃ δ:ℝ,0<δ ∧ ∀ v:ℕ,((range L).filter (fun i=>closeValue P T U δ (v+i))).card≤P.natDegree := by
  exact blocks_of_nodes P T U L (fun S size=>separated_nodes P degree S size T U ti ui)

/-- A bound in fixed-width blocks counts every translated interval,
with one incomplete block at the end. -/
theorem count_from_blocks (E:ℕ→Prop) (L r:ℕ) (lp:0<L)
    (block:∀ u:ℕ,((range L).filter (fun i=>E (u+i))).card≤r) (b V:ℕ) :
    ((range V).filter (fun i=>E (b+i))).card≤(V/L+1)*r := by
  let A (m:ℕ):=(range L).filter (fun i=>E (b+m*L+i))
  let B (m:ℕ):=(A m).image (fun i=>m*L+i)
  have sub:(range V).filter (fun i=>E (b+i))⊆(range (V/L+1)).biUnion B:=by
    intro i hi
    obtain ⟨pos,hit⟩:=mem_filter.mp hi
    have idx:=mem_range.mp pos
    have eq:i/L*L+i%L=i:=by rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
    refine mem_biUnion.mpr ⟨i/L,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right idx.le)),?_⟩
    exact mem_image.mpr ⟨i%L,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ lp),by rwa [add_assoc,eq]⟩,eq⟩
  exact (card_le_card sub).trans ((card_biUnion_le ..).trans (calc
    _ ≤ ∑ _m∈range (V/L+1),r := sum_le_sum (fun m _=>(card_image_le.trans (block (b+m*L))))
    _ = _ := by simp))

#print axioms irrational_blocks
#print axioms block_separation
#print axioms count_from_blocks
end Green33PolynomialBudgets
