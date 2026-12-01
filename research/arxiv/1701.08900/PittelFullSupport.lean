import PittelRankHistogram

/-! On full support every firm must receive its own first choice. -/

set_option pp.fullNames true
open Finset

namespace Arxiv.«1701.08900».RankPatterns

def firstSlots {n : ℕ} (i : Fin n) : Fin n := ⟨0,Nat.zero_lt_of_lt i.isLt⟩

theorem unique_disjoint {n : ℕ} {W : Type*} (r : Rows n W)
    (hd : Function.Injective (fun z : Fin n × Fin n => r z.1 z.2))
    (w : W → Equiv.Perm (Fin n)) : slotCount r w=1 := by
  classical
  have hv : Valid r w firstSlots := by
    constructor
    · intro i k h
      exact congrArg Prod.fst (hd (a₁:=(i,firstSlots i)) (a₂:=(k,firstSlots k)) h)
    · intro i j h
      exact False.elim (Nat.not_lt_zero _ h)
  change Nat.card {s // Valid r w s}=1
  rw [Nat.card_eq_fintype_card]
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨firstSlots,hv⟩,?_⟩
  rintro ⟨s,hs⟩
  apply Subtype.ext
  funext i
  apply Fin.ext
  change (s i).val=0
  by_contra! h
  have hlt : firstSlots i < s i := Nat.pos_of_ne_zero h
  obtain ⟨k,hk,_⟩ := hs.2 i (firstSlots i) hlt
  have he := hd (a₁:=(k,s k)) (a₂:=(i,firstSlots i)) hk
  have hki : k=i := congrArg Prod.fst he
  subst k
  exact h (congrArg (fun z : Fin n × Fin n => z.2.val) he)

theorem full_bijective {n : ℕ} (r : Rows n (Fin (n^2))) (hc : Covers r) :
    Function.Bijective (fun z : Fin n × Fin n => r z.1 z.2) := by
  apply (Fintype.bijective_iff_surjective_and_card _).2
  constructor
  · intro x
    obtain ⟨i,j,h⟩ := hc x
    exact ⟨(i,j),h⟩
  · simp [pow_two]

noncomputable def fullCoverEquiv (n : ℕ) :
    {r : Rows n (Fin (n^2)) // Covers r} ≃ ((Fin n × Fin n) ≃ Fin (n^2)) where
  toFun r := Equiv.ofBijective _ (full_bijective r.val r.property)
  invFun e := ⟨fun i => ⟨fun j => e (i,j),fun _ _ h => congrArg Prod.snd (e.injective h)⟩,
    fun x => ⟨(e.symm x).1,(e.symm x).2,e.apply_symm_apply x⟩⟩
  left_inv r := by apply Subtype.ext; funext i; exact Function.Embedding.ext (fun _ => rfl)
  right_inv e := by ext x; rfl

theorem top_coefficient (n : ℕ) (f : ℕ → ℝ) :
    coefficient n (n^2) f = (n^2).factorial * f 1 := by
  classical
  unfold coefficient
  have H (r : {r : Rows n (Fin (n^2)) // Covers r}) :
      weight f r.val = f 1 := by
    simp [weight,unique_disjoint r.val (full_bijective r.val r.property).1,avg_const]
  simp only [H,sum_const,card_univ,nsmul_eq_mul]
  let e : Fin n × Fin n ≃ Fin (n^2) := Fintype.equivOfCardEq (by simp [pow_two])
  rw [Fintype.card_congr (fullCoverEquiv n),Fintype.card_equiv e]
  simp [pow_two]

#print axioms Arxiv.«1701.08900».RankPatterns.unique_disjoint
#print axioms Arxiv.«1701.08900».RankPatterns.top_coefficient

end Arxiv.«1701.08900».RankPatterns
