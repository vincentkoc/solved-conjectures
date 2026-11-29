import Mathlib

/-! Select a different prime for each unwanted affine form, allowing finitely many
bad primes per row. The budget counts the distinct divisors of the determinants. -/
namespace CunninghamChain.GrowingDepth
open Finset

theorem distinct_choices {ι : Type*} [DecidableEq ι] {α : Type*} [DecidableEq α] [Nonempty α] (S : Finset α) (F : Finset ι)
    (bad : ι → Finset α) (b : ℕ) (space : F.card+b ≤ S.card)
    (bound : ∀ i∈F, (bad i).card ≤ b) : ∃ g : ι → α,
    Set.InjOn g F ∧ ∀ i∈F, g i∈S ∧ g i∉bad i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.choice ‹Nonempty α›,by simp,by simp⟩
  | @insert i F hi ih =>
    rw [card_insert_of_notMem hi] at space
    obtain ⟨g,inj,good⟩ := ih (by omega) (fun j hj => bound j (mem_insert_of_mem hj))
    have count : (F.image g ∪ bad i).card < S.card := by
      have h := card_union_le (F.image g) (bad i)
      have k := bound i (mem_insert_self ..)
      have := card_image_le (s:=F) (f:=g)
      omega
    obtain ⟨p,hp,free⟩ := exists_mem_notMem_of_card_lt_card count
    have skip : p∉F.image g ∧ p∉bad i := by simpa using free
    refine ⟨Function.update g i p,?_,?_⟩
    · intro u hu v hv eq
      simp only [coe_insert,Set.mem_insert_iff,mem_coe] at hu hv
      rcases hu with rfl|hu <;> rcases hv with rfl|hv
      · rfl
      · have ne : v≠u := fun e => hi (e ▸ hv)
        simp [Function.update,ne] at eq
        exact False.elim (skip.1 (eq ▸ mem_image_of_mem g hv))
      · have ne : u≠v := fun e => hi (e ▸ hu)
        simp [Function.update,ne] at eq
        exact False.elim (skip.1 (eq ▸ mem_image_of_mem g hu))
      · have un : u≠i := fun e => hi (e ▸ hu)
        have vn : v≠i := fun e => hi (e ▸ hv)
        exact inj hu hv (by simpa [Function.update,un,vn] using eq)
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa using And.intro hp skip.2
      · have ne : j≠i := fun e => hi (e ▸ hj)
        simpa [Function.update,ne] using good j hj

theorem divisor_budget {n t : ℕ} (pos : 0<n) (size : n≤2^t) : n.primeFactors.card≤t := by
  have low : 2^n.primeFactors.card ≤ ∏ p∈n.primeFactors,p := by
    simpa using (prod_le_prod' (s:=n.primeFactors) (f:=fun _ => (2:ℕ)) (g:=id)
      fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have le := low.trans ((Nat.le_of_dvd pos n.prod_primeFactors_dvd).trans size)
  exact (pow_le_pow_iff_right₀ (by decide : 1<(2:ℕ))).mp le

#print axioms distinct_choices
#print axioms divisor_budget
end CunninghamChain.GrowingDepth
