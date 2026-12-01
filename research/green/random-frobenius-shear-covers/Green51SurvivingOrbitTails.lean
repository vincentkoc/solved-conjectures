import Green51BinaryOrbitIncidenceMoments

/-! # coverage bounds from the first two survivor moments -/

open scoped Pointwise

open Finset
open scoped Classical BigOperators

namespace Green51RandomFrobeniusShears

theorem zero_sandwich {A : Type*} [Fintype A] [Nonempty A] (w : A → ℕ) {μ a : ℚ} (pos : 0<μ)
    (mean : (∑ b,(w b:ℚ))/Fintype.card A=μ)
    (square : (∑ b,(w b:ℚ)^2)/Fintype.card A=μ*(μ+1-a)) :
    let p := ((univ.filter (fun b => w b=0)).card:ℚ)/Fintype.card A
    1-μ ≤ p ∧ p*(μ+1-a) ≤ 1-a := by
  classical
  let T : ℚ := Fintype.card A
  have tp : 0<T := by dsimp [T];exact_mod_cast Fintype.card_pos (α:=A)
  let O := univ.filter (fun b => w b≠0)
  let Z := univ.filter (fun b => w b=0)
  have split : Z.card+O.card=Fintype.card A := by
    simpa [O,Z] using card_filter_add_card_filter_not (s := (univ : Finset A)) (fun b => w b=0)
  have complement : (O.card:ℚ)/T=1-(Z.card:ℚ)/T := by
    have eq : (Z.card:ℚ)+O.card=T := by dsimp [T];exact_mod_cast split
    field_simp [tp.ne']
    linarith
  have restrict (n : ℕ) (hn : 0<n) : ∑ b∈O,(w b:ℚ)^n = ∑ b,(w b:ℚ)^n := by
    apply sum_subset (subset_univ O)
    intro b _ outside
    have zero : w b=0 := by simpa [O] using outside
    simp [zero,hn.ne']
  have markov : (O.card:ℚ) ≤ ∑ b,(w b:ℚ) := by
    calc _ = ∑ _∈O,(1:ℚ) := by simp
         _ ≤ ∑ b∈O,(w b:ℚ) := by
           apply sum_le_sum
           intro b hb
           have h : w b≠0 := (mem_filter.mp hb).2
           exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
         _ = _ := by simpa using restrict 1 (by decide)
  have cs := sq_sum_le_card_mul_sum_sq (s := O) (f := fun b => (w b:ℚ))
  have rw1 : ∑ b∈O,(w b:ℚ)=∑ b,(w b:ℚ) := by simpa using restrict 1 (by decide)
  rw [rw1,restrict 2 (by decide)] at cs
  have norm : μ^2 ≤ ((O.card:ℚ)/T)*(μ*(μ+1-a)) := by
    calc μ^2 = (∑ b,(w b:ℚ))^2/T^2 := by rw [←mean,div_pow]
         _ ≤ (O.card*(∑ b,(w b:ℚ)^2))/T^2 := by gcongr
         _ = _ := by rw [←square];change _=(_/T)*(_/T);ring
  change 1-μ ≤ (Z.card:ℚ)/T ∧ ((Z.card:ℚ)/T)*(μ+1-a) ≤ 1-a
  constructor
  · have le : (O.card:ℚ)/T ≤ μ :=
      (div_le_div_of_nonneg_right markov tp.le).trans_eq mean
    rw [complement] at le
    linarith
  · rw [complement] at norm
    have reduced : μ ≤ (1-(Z.card:ℚ)/T)*(μ+1-a) := by
      apply le_of_mul_le_mul_left (a := μ) _ pos
      nlinarith only [norm]
    linarith only [reduced]

end Green51RandomFrobeniusShears

#print axioms Green51RandomFrobeniusShears.zero_sandwich
