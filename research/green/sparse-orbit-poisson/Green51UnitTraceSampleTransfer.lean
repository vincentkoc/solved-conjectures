import Green51UniformEmbeddingTransfer
import Green51SparseUniformPoissonLaw

/-! # Transferring uniform trace samples to the original unit rows -/

open scoped Pointwise

open Finset Green51FibreBalance Green51BalancedOmissions Green51RandomCubicWindow
open Green51RandomFrobeniusShears
open scoped Classical Topology

namespace Green51SparseOrbitCounts

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def embedUnits (n : ℕ) : (Fin n → Kˣ×K) ↪ (Fin n → K×K) where
  toFun v i := ((v i).2,((v i).1:K))
  inj' := by
    intro x y h
    funext i
    exact Prod.ext (Units.ext (congrArg Prod.snd (congrFun h i))) (congrArg Prod.fst (congrFun h i))

theorem puncture_ratio (n : ℕ) :
    (Fintype.card (Fin n → Kˣ×K):ℝ)/Fintype.card (Fin n → K×K)=
      (1-1/(Fintype.card K:ℝ))^n := by
  have qpos : 0 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos (α:=K)
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_units,
    Nat.cast_pow,Nat.cast_mul,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero),Nat.cast_one,←div_pow]
  congr 1
  field_simp <;> ring

theorem puncture_error (n : ℕ) (P : (Fin n → K×K) → Prop) :
    |event_mean (fun v : Fin n → Kˣ×K => P (embedUnits n v))-event_mean P|≤
      (n:ℝ)/Fintype.card K := by
  have h := event_embedding (embedUnits (K:=K) n) P
  rw [puncture_ratio] at h
  have qpos : 0 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos (α:=K)
  have one : (1:ℝ)≤Fintype.card K := by exact_mod_cast Fintype.card_pos (α:=K)
  have inv : (1:ℝ)/Fintype.card K≤1 := (div_le_one qpos).mpr one
  have b := one_add_mul_le_pow (a:=-(1/(Fintype.card K:ℝ))) (by linarith) n
  apply h.trans
  rw [show (n:ℝ)/Fintype.card K=(n:ℝ)*(1/Fintype.card K) by ring,sub_eq_add_neg (1:ℝ) (1/Fintype.card K)]
  linarith

theorem rowset_mem (p : K×K) (c : F) (u : Kˣ×K) :
    u∈rowSet p c ↔ traceValue p u=c := by
  classical
  simp only [rowSet,mem_filter,mem_univ,true_and]

theorem event_mem {n : ℕ} (p : K×K) (c : F) (u : Fin n → Kˣ×K) :
    u∈event (Fin n) p c ↔ ∀ i,traceValue p (u i)=c := by
  simp only [event,Fintype.mem_piFinset,rowset_mem]

theorem punctured_omission (D : Finset (K×K)) (c : F) {n : ℕ} (v : Fin n → Kˣ×K) :
    (omitted D c (embedUnits n v)).card = survivors D (fun p => event (Fin n) p c) v := by
  classical
  unfold survivors
  apply congrArg Finset.card
  ext p
  simp only [omitted,mem_filter,event_mem]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  change (Algebra.trace F K ((v i).2*p.1+((v i).1:K)*p.2)=c) ↔ _
  rw [mul_comm (v i).2,mul_comm ((v i).1:K)]
  rfl

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.embedUnits
#print axioms Green51SparseOrbitCounts.puncture_ratio
#print axioms Green51SparseOrbitCounts.puncture_error
#print axioms Green51SparseOrbitCounts.rowset_mem
#print axioms Green51SparseOrbitCounts.event_mem
#print axioms Green51SparseOrbitCounts.punctured_omission
