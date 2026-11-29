import Mathlib

/-! Squarefree moduli in higher prime-sample moments. A k-tuple can
repeat any prime. Its distinct entries are determined by their product. -/
namespace CunninghamChain.OrbitMoments
open Finset
open scoped Classical
noncomputable section

def support {k : ℕ} (u : Fin k→ℕ) := univ.image u
def squarefreeModulus {k : ℕ} (u : Fin k→ℕ) := ∏ q∈support u,q

private theorem prod_inj {T U : Finset ℕ} (tpr : ∀ q∈T,q.Prime) (upr : ∀ q∈U,q.Prime)
    (eq : (∏ q∈T,q)=∏ q∈U,q) : T=U := by
  have sub {A B : Finset ℕ} (ap : ∀ q∈A,q.Prime) (bp : ∀ q∈B,q.Prime)
      (prod : (∏ q∈A,q)=∏ q∈B,q) : A⊆B := by
    intro q hq
    have qp := ap q hq
    have dv := dvd_prod_of_mem (f:=id) hq
    change q∣∏ q∈A,q at dv
    rw [prod] at dv
    obtain ⟨p,hp,pd⟩ := (qp.prime.dvd_finsetProd_iff id).mp dv
    exact ((Nat.prime_dvd_prime_iff_eq qp (bp p hp)).mp pd) ▸ hp
  exact Subset.antisymm (sub tpr upr eq) (sub upr tpr eq.symm)

private theorem tuple_mem {k : ℕ} {S : Finset ℕ} {u : Fin k→ℕ}
    (hu : u∈Fintype.piFinset (fun _ : Fin k => S)) : support u ⊆ S := by
  intro q hq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hq
  exact (Fintype.mem_piFinset.mp hu) i

/-- Over the full ordered moment expansion, a squarefree modulus carries
at most k^k copies of its discrepancy, including all repeated entries. -/
theorem tuple_modulus_budget (S : Finset ℕ) (k y : ℕ) (hy : 1≤y)
    (pr : ∀ q∈S,q.Prime) (small : ∀ q∈S,q≤y) (g : ℕ→ℝ) (pos : ∀ m≥1,0≤g m) :
    ∑ u∈Fintype.piFinset (fun _ : Fin k => S),g (squarefreeModulus u) ≤
      (k:ℝ)^k*∑ m∈Icc 1 (y^k),g m := by
  let V := Fintype.piFinset (fun _ : Fin k => S)
  have sup (u : Fin k→ℕ) : (support u).card ≤ k := by simpa [support] using (card_image_le (s:=univ) (f:=u))
  have incl (u : Fin k→ℕ) (hu : u∈V) : squarefreeModulus u∈Icc 1 (y^k) := by
    apply mem_Icc.mpr
    constructor
    · exact prod_pos fun q h => (pr q (tuple_mem hu h)).pos
    · calc
        _ ≤ ∏ _q∈support u,y := prod_le_prod' fun q h => small q (tuple_mem hu h)
        _ = y^(support u).card := by simp
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (sup u)
  have fiber (m : ℕ) : (V.filter fun u => squarefreeModulus u=m).card≤k^k := by
    let A := V.filter fun u => squarefreeModulus u=m
    rcases A.eq_empty_or_nonempty with empty|⟨v,hv⟩
    · change A.card≤_;simp [empty]
    obtain ⟨vm,ev⟩ := mem_filter.mp hv
    have sub : A⊆Fintype.piFinset (fun _ : Fin k => support v) := by
      intro u hu
      obtain ⟨um,eu⟩ := mem_filter.mp hu
      have eq := prod_inj (fun q h => pr q (tuple_mem um h)) (fun q h => pr q (tuple_mem vm h)) (eu.trans ev.symm)
      exact Fintype.mem_piFinset.mpr fun i => eq ▸ mem_image_of_mem u (mem_univ i)
    exact (card_le_card sub).trans (by simpa using Nat.pow_le_pow_left (sup v) k)
  change ∑ u∈V,g (squarefreeModulus u) ≤ _
  rw [←sum_fiberwise_of_maps_to' incl g,mul_sum]
  apply sum_le_sum
  intro m hm
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber m) (pos m (mem_Icc.mp hm).1)

#print axioms tuple_modulus_budget
end
end CunninghamChain.OrbitMoments
