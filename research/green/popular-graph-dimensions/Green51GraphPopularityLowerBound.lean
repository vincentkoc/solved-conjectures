import Green51CountingPopularRows
import Green51PopularRowFrequency

/-! # A simultaneous lower bound on the size of the physical popular sumset -/

open scoped Pointwise

open Finset Green53BasisHoles Green51SparseFlatMatchings Green51TypicalGraphDoubles
namespace Green51PopularGraphDimensions
open scoped Classical Pointwise

theorem popular_as_rows {n x m : ℕ} (E : Cube n≃+Cube x×Cube m) (f : Cube x→Cube m) (h : ℕ) :
    (popular (sample E.toEquiv f) h).card=∑ a : Cube x, (heavy_row f a h).card := by
  classical
  let D := popular (sample E.toEquiv f) h
  let pairs := univ.filter fun z : Cube x×Cube m => h≤(graph_reps f z.1 z.2).card
  have eq : D.map E.toEquiv.toEmbedding=pairs := by
    ext z
    rcases z with ⟨a,u⟩
    simp only [mem_map_equiv,D,popular,pairs,mem_filter,mem_univ,true_and]
    exact (congrArg (fun k : ℕ => h≤k) (row_card E f a u)).to_iff
  change D.card=_
  rw [←card_map (f:=E.toEquiv.toEmbedding),eq]
  simp only [pairs,heavy_row,card_filter,Fintype.sum_prod_type]

noncomputable def low_mass {n x m : ℕ} (E : Cube n≃+Cube x×Cube m) (j : ℕ) :
    Finset (Cube x→Cube m) := univ.filter fun f =>
      2^((j+2)*2^j+3)*(popular (sample E.toEquiv f) (2*2^j)).card<2^x*2^m

theorem low_mass_count {n x m j : ℕ} (E : Cube n≃+Cube x×Cube m) (jm : j<x) (mx : m≤x) :
    2^m*(low_mass E j).card≤8*2^((j+2)*2^j)*Fintype.card (Cube x→Cube m) := by
  classical
  let A := (univ:Finset (Cube x)).erase 0
  let r := fun (f : Cube x→Cube m) (a : Cube x) => (heavy_row f a (2*2^j)).card
  let b := (j+2)*2^j
  let v := 2^(b+1)
  have xpos : 2≤2^x := by simpa using (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤x by omega))
  have card : A.card+1=2^x := by
    dsimp [A]; rw [card_erase_add_one (mem_univ 0),card_univ];simp [Cube,Fintype.card_pi]
  have pos : 0<A.card := by omega
  have all := shortage_count A r v (2^m) (4*2^b*Fintype.card (Cube x→Cube m)) pos (by
    intro a ha;exact row_bad_count jm mx (ne_of_mem_erase ha))
  have sub : low_mass E j ⊆ scarce_samples A r v (2^m) := by
    intro f hf
    have h := (mem_filter.mp hf).2
    change 2^(b+3)*(popular (sample E.toEquiv f) (2*2^j)).card<2^x*2^m at h
    rw [popular_as_rows] at h
    have bounds : (∑ a∈A, r f a)≤∑ a : Cube x, r f a :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros;omega)
    have space : 2^x≤2*A.card := by omega
    have p : 2^(b+3)=4*v := by dsimp [v];rw [show b+3=(b+1)+2 by omega,pow_add];ring
    rw [p] at h
    change 4*v*(∑ a : Cube x, r f a)<2^x*2^m at h
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    change 2*v*(∑ a∈A, r f a)<A.card*2^m
    nlinarith only [Nat.mul_le_mul_left (4*v) bounds,Nat.mul_le_mul_right (2^m) space,h]
  apply (Nat.mul_le_mul_left (2^m) (card_le_card sub)).trans
  exact all.trans_eq (by dsimp only [b];ring)

end Green51PopularGraphDimensions

#print axioms Green51PopularGraphDimensions.popular_as_rows
#print axioms Green51PopularGraphDimensions.low_mass
#print axioms Green51PopularGraphDimensions.low_mass_count
