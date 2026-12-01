import Green51BinaryTraceFibres

/-! # one and two surviving cells across independent coefficient rows -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51RandomCubicWindow

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def rowSet (p : K×K) (c : F) : Finset (Kˣ×K) :=
  univ.filter (fun x => traceValue p x=c)

noncomputable def event (I : Type*) [Fintype I] (p : K×K) (c : F) : Finset (I → Kˣ×K) :=
  Fintype.piFinset (fun _ => rowSet p c)

variable (I : Type*) [Fintype I]

theorem row_prob (p : K×K) (nz : p.1≠0) (c : F) :
    ((event I p c).card:ℚ)/Fintype.card (I → Kˣ×K)=(1/2:ℚ)^Fintype.card I := by
  have h : 2*((rowSet p c).card:ℚ)=Fintype.card (Kˣ×K) := by
    exact_mod_cast single_card p nz c
  have pos : (0:ℚ)<Fintype.card (Kˣ×K) := by exact_mod_cast Fintype.card_pos
  have eq : ((rowSet p c).card:ℚ)/Fintype.card (Kˣ×K)=1/2 := by
    apply (div_eq_iff pos.ne').mpr
    linarith
  simp only [event,Fintype.card_piFinset,Finset.prod_const,card_univ,Fintype.card_pi,
    Nat.cast_pow,←div_pow,eq]

theorem intersection_prob (p r : K×K) (np : p.1≠0) (nr : r.1≠0) (diff : p≠r) (c : F) :
    (((event I p c∩event I r c).card:ℕ):ℚ)/Fintype.card (I → Kˣ×K) ≤
      (1/4:ℚ)^Fintype.card I := by
  let J := univ.filter (fun x => traceValue p x=c ∧ traceValue r x=c)
  have eq : event I p c∩event I r c=Fintype.piFinset (fun _ : I => J) := by
    ext b
    simp only [event,Fintype.mem_piFinset,mem_inter,rowSet,J,mem_filter,mem_univ,true_and]
    exact (forall_and).symm
  have h : 4*(J.card:ℚ) ≤ Fintype.card (Kˣ×K) := by exact_mod_cast pair_card_bound p r np nr diff c
  have pos : (0:ℚ)<Fintype.card (Kˣ×K) := by exact_mod_cast Fintype.card_pos
  have small : (J.card:ℚ)/Fintype.card (Kˣ×K) ≤ 1/4 := by
    apply (div_le_iff₀ pos).mpr
    linarith
  rw [eq]
  simp only [Fintype.card_piFinset,Finset.prod_const,card_univ,Fintype.card_pi,Nat.cast_pow,←div_pow]
  gcongr

end Green51RandomCubicWindow

#print axioms Green51RandomCubicWindow.row_prob
#print axioms Green51RandomCubicWindow.intersection_prob
