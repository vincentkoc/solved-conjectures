import Green51SeparatedFactorCriterion

/-! # Sufficient coordinate conditions for attaining every divisor readout -/

open scoped Pointwise

namespace Green51PrimeTupleSpectra

open Finset Green50Downsets Green51NestedRootSizes Green51BoundaryPairs Green51FullDivisorSpectra
open scoped Classical Pointwise

def testCutoff (r : ℕ) := 32*2^(r+1)

def Captures (r k : ℕ) : Prop := Stratum r k

theorem captured_square {r k : ℕ} (good : Captures r k) :
    Squarefree k ∧ k.primeFactors.card=r ∧ ∃ (n : ℕ) (B : Finset (Cube n)) (u : Cube n),
    u≠0 ∧ B+B=univ.erase u ∧ B.card=k ∧ 2^n≤2^(r+1)*k ∧
    AllSplits B u ∧ rootSizes B=readouts k ∧ (rootSizes B).card=2^(r-1) := by
  obtain ⟨⟨n,B,u,_,z,nz,hole,sz,room,all⟩,sf,ct,_,rd⟩ := good
  have eq := realize_readouts nz hole (card_pos.mpr ⟨0,z⟩) all
  rw [sz] at eq
  exact ⟨sf,ct,n,B,u,nz,hole,sz,room,all,eq,eq ▸ rd⟩

theorem separated_sample {r : ℕ} (rp : 0<r) (f : Fin r→ℕ) (pr : ∀ i, (f i).Prime)
    (large : ∀ i, testCutoff r<f i) (sep : ∀ i j, i≠j → f i≤f j → (f i)^(r+1)<f j) :
    Captures r (∏ i, f i) := by
  have mono (i : Fin r) : f i≤(f i)^(r+1) := by
    have exp := Nat.pow_le_pow_right (pr i).pos (show 1≤r+1 by omega)
    simpa only [pow_one] using exp
  have inject : Function.Injective f := by
    intro i j eq
    by_contra dif
    have s := sep i j dif eq.le
    have m := mono i
    omega
  let S := univ.image f
  have card : S.card=r := by simp [S,card_image_of_injective _ inject]
  have ne : S.Nonempty := card_pos.mp (by omega)
  have prod : (∏ p∈S, p)=∏ i, f i := by unfold S; rw [prod_image (fun _ _ _ _ h => inject h)]
  have primes : ∀ p∈S, p.Prime ∧ 10≤p := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    have x := large i
    unfold testCutoff at x
    have v : 0<2^(r+1) := by positivity
    exact ⟨pr i,by omega⟩
  have gap : ∀ p∈S, ∀ q∈S, p<q → 32*2^(r+1)*p^r≤q := by
    intro p hp q hq pq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    have ij : i≠j := fun h => pq.ne (congrArg f h)
    have e := sep i j ij pq.le
    rw [pow_succ,mul_comm] at e
    exact (Nat.mul_le_mul_right _ (large i).le).trans e.le
  have model := separated_stratum r S ne card.le primes gap
  rwa [card,prod] at model

end Green51PrimeTupleSpectra

#print axioms Green51PrimeTupleSpectra.testCutoff
#print axioms Green51PrimeTupleSpectra.Captures
#print axioms Green51PrimeTupleSpectra.captured_square
#print axioms Green51PrimeTupleSpectra.separated_sample
