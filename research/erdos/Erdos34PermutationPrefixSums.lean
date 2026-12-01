import FormalConjectures.ErdosProblems.«34»

/-! Encode the host's inclusive intervals by their two distinct prefix cuts.
All discrepancies are integers, so exchanging two permutations preserves the model. -/

open Finset

namespace Erdos34PermutationPrefixSums

def before {n : ℕ} (c : Fin (n+1)) : Finset (Fin n) := univ.filter (fun i => i.val<c.val)

def prefixSum {n : ℕ} (p : Equiv.Perm (Fin n)) (c : Fin (n+1)) : ℤ :=
  ∑ i∈before c,((p i).val+1:ℕ)

def values {n : ℕ} (f : Fin (n+1) → ℤ) : Finset ℤ :=
  (univ.filter (fun t : Fin (n+1) × Fin (n+1) => t.1<t.2)).image
    (fun t => f t.2-f t.1)

theorem mem_values {n : ℕ} {f : Fin (n+1) → ℤ} {z : ℤ} :
    z∈values f ↔ ∃ i j, i<j ∧ f j-f i=z := by
  simp [values]

theorem interval_sub {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) (h : i≤j) :
    prefixSum p j.succ - prefixSum p i.castSucc = (∑ x∈Icc i j,((p x).val+1:ℕ) : ℕ) := by
  have sub : before i.castSucc ⊆ before j.succ := by
    intro x hx
    simp only [before,mem_filter,mem_univ,true_and,Fin.val_castSucc,Fin.val_succ] at hx ⊢
    omega
  have diff : before j.succ \ before i.castSucc = Icc i j := by
    ext x
    simp only [mem_sdiff,before,mem_filter,mem_univ,true_and,Fin.val_castSucc,Fin.val_succ,mem_Icc,
      Fin.le_def]
    omega
  have eq := sum_sdiff sub (f:=fun x : Fin n => (((p x).val+1:ℕ):ℤ))
  rw [diff] at eq
  push_cast
  change _ - _ = _
  unfold prefixSum
  push_cast at eq ⊢
  linarith only [eq]

theorem host_values {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (Erdos34.consecutiveSums n p).image (fun x : ℕ => (x:ℤ)) = values (prefixSum p) := by
  ext z
  constructor
  · intro hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨i,j⟩,ht,rfl⟩ := mem_image.mp hq
    have hij : i≤j := (mem_filter.mp ht).2
    apply mem_values.mpr
    exact ⟨i.castSucc,j.succ,by change i.val<j.val+1; omega,interval_sub p i j hij⟩
  · intro hz
    obtain ⟨c,d,lt,rfl⟩ := mem_values.mp hz
    have hcd : c.val<d.val := lt
    let i : Fin n := ⟨c.val,by omega⟩
    let j : Fin n := ⟨d.val-1,by omega⟩
    have hi : i.castSucc=c := Fin.ext rfl
    have hj : j.succ=d := by apply Fin.ext; change d.val-1+1=d.val; omega
    have h : i≤j := by change c.val≤d.val-1; omega
    let q := ∑ x∈Icc i j,((p x).val+1)
    have hq : q∈Erdos34.consecutiveSums n p :=
      mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    apply mem_image.mpr
    exact ⟨q,hq,by rw [←hi,←hj]; exact (interval_sub p i j h).symm⟩

theorem card_host {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (Erdos34.consecutiveSums n p).card=(values (prefixSum p)).card := by
  rw [←host_values,card_image_of_injective _ Nat.cast_injective]

end Erdos34PermutationPrefixSums
