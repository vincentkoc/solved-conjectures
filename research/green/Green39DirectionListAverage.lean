import Green39DirectionFrequency

/-! # Averaging over ordered direction catalogues -/

open Finset Real
open scoped Classical

namespace Green39DirectionListAverage

variable {I X : Type*} [Fintype I] [DecidableEq I]

theorem avoiding_count (G : Finset I) (n : ℕ) :
    ((univ : Finset (Fin n → I)).filter (fun f => ∀ i,f i∉G)).card =
      (Fintype.card I-G.card)^n := by
  classical
  let e : {f : Fin n → I // ∀ i,f i∉G} ≃ (Fin n → {d : I // d∉G}) :=
    Equiv.subtypePiEquivPi (β:=fun _ : Fin n => I) (p:=fun _ d => d∉G)
  have eq := Fintype.card_congr e
  simpa only [Fintype.card_subtype, Fintype.card_fun,Fintype.card_fin,filter_not,
    filter_mem_eq_inter,univ_inter,card_sdiff_of_subset (subset_univ G),card_univ] using eq

noncomputable def missed (S : Finset X) (G : X → Finset I) {n : ℕ} (f : Fin n → I) : ℕ :=
  (S.filter (fun a => ∀ i, f i∉G a)).card

theorem sum_missed (S : Finset X) (G : X → Finset I) (n : ℕ) :
    ∑ f : Fin n → I, missed S G f = ∑ a∈S,(Fintype.card I-(G a).card)^n := by
  classical
  simp only [missed,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simpa only [card_filter] using avoiding_count (G a) n

theorem total [Nonempty I] (S : Finset X) (G : X → Finset I) (n : ℕ) : ∑ f : Fin n → I, (missed S G f:ℝ) =
      ∑ a∈S, (1-((G a).card:ℝ)/(Fintype.card I:ℝ))^n * (Fintype.card I:ℝ)^n := by
    let N : ℝ := Fintype.card I
    have pos : 0<N := by dsimp [N];exact_mod_cast (Fintype.card_pos : 0<Fintype.card I)
    have eq := congrArg (Nat.cast (R:=ℝ)) (sum_missed S G n)
    push_cast at eq
    rw [eq]
    apply sum_congr rfl
    intro a _
    have fit : (G a).card≤Fintype.card I := card_le_univ _
    rw [Nat.cast_sub fit,←mul_pow]
    change (N-(G a).card)^n=((1-(G a).card/N)*N)^n
    congr 1;field_simp

theorem exists_list [Nonempty I] (S : Finset X) (G : X → Finset I) (n : ℕ) :
    ∃ f : Fin n → I,(missed S G f:ℝ) ≤
      ∑ a∈S, (1-((G a).card:ℝ)/(Fintype.card I:ℝ))^n := by
  classical
  let N : ℝ := Fintype.card I
  have cmp : ∑ f : Fin n → I, (missed S G f:ℝ) ≤
      ∑ _f : Fin n → I, ∑ a∈S,(1-((G a).card:ℝ)/N)^n := by
    rw [total,←sum_mul]
    simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
    exact le_of_eq (mul_comm ..)
  obtain ⟨f,_,h⟩ := exists_le_of_sum_le univ_nonempty cmp
  exact ⟨f,h⟩

#print axioms avoiding_count
#print axioms total
#print axioms sum_missed
#print axioms exists_list

end Green39DirectionListAverage
