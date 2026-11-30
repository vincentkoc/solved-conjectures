import Mathlib

/-! A degree-five extension supplies large affine charts by averaging. -/

namespace Green74AffineChartAverage

open Finset

variable {K F : Type*} [Field K] [Field F] [Fintype K] [Fintype F] [Algebra K F]

/-- Count nonzero first coordinates. Multiplication by a fixed nonzero site
permutes the entire extension field. -/
theorem per_site [DecidableEq K] (e : F ≃ₗ[K] K × (Fin 4 → K)) (x : F) (hx : x ≠ 0) :
    (∑ l : F, if (e (l*x)).1 ≠ 0 then 1 else 0 : ℕ) =
      (Fintype.card K-1)*(Fintype.card K)^4 := by
  let g := (Equiv.mulRight₀ x hx).trans e.toEquiv
  have eq := g.sum_comp (fun w : K × (Fin 4 → K) => if w.1 ≠ 0 then (1:ℕ) else 0)
  change (∑ l : F, if (g l).1 ≠ 0 then 1 else 0) = _
  rw [eq,Fintype.sum_prod_type]
  change (∑ a : K, ∑ _ : Fin 4 → K, if a ≠ 0 then (1:ℕ) else 0) = _
  rw [sum_comm]
  have h : (univ.filter fun a : K => a ≠ 0) = univ.erase 0 := by ext; simp [and_comm]
  simp only [sum_boole,h,card_erase_of_mem (mem_univ _),card_univ,Nat.cast_id,sum_const,
    nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin]
  exact Nat.mul_comm _ _

/-- For a site family indexed by a centre and a nonzero parameter, one affine
chart retains at least the square of one less than the field order. -/
theorem chart [DecidableEq K] (e : F ≃ₗ[K] K × (Fin 4 → K))
    (X : K × Kˣ → F) (nz : ∀ i, X i ≠ 0) :
    ∃ E : F ≃ₗ[K] K × (Fin 4 → K),
      (Fintype.card K-1)^2 ≤ (univ.filter fun i => (E (X i)).1 ≠ 0).card := by
  classical
  let S (l : F) := univ.filter fun i => (e (l*X i)).1 ≠ 0
  obtain ⟨l,_,mx⟩ := univ.exists_max_image (fun v : F => (S v).card) univ_nonempty
  let q := Fintype.card K
  have order : Fintype.card F = q^5 := by
    rw [Fintype.card_congr e.toEquiv,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    dsimp [q]; ring
  have tot : ∑ v : F, (S v).card = (q*(q-1))*((q-1)*q^4) := by
    calc
      _ = ∑ v : F, ∑ i : K × Kˣ, if (e (v*X i)).1 ≠ 0 then 1 else 0 := by
        congr 1
        ext v
        exact (Finset.sum_boole (R := ℕ) (fun i => (e (v*X i)).1 ≠ 0) univ).symm
      _ = ∑ i : K × Kˣ, ∑ v : F, if (e (v*X i)).1 ≠ 0 then 1 else 0 :=
        sum_comm
      _ = _ := by simp only [per_site e _ (nz _),sum_const,card_univ,Fintype.card_prod,
          Fintype.card_units,nsmul_eq_mul,q,Nat.cast_id]
  have upper : ∑ v : F, (S v).card ≤ Fintype.card F * (S l).card := by
    simpa using (sum_le_sum fun v hv => mx v hv)
  have pos : 0 < q := Fintype.card_pos
  have large : (q-1)^2 ≤ (S l).card := by
    rw [tot,order] at upper
    have scaled : q^5*(q-1)^2 ≤ q^5*(S l).card := by
      convert upper using 1 <;> ring
    exact Nat.le_of_mul_le_mul_left scaled (pow_pos pos 5)
  have ln : l ≠ 0 := by
    intro zero
    have card0 : (S l).card=0 := by simp [S,zero]
    have q₂ : 1 < q := Fintype.one_lt_card
    rw [card0] at large
    have := pow_pos (Nat.sub_pos_of_lt q₂) 2
    omega
  let m := (LinearEquiv.smulOfNeZero F F l ln).restrictScalars K
  exact ⟨m.trans e,large⟩

end Green74AffineChartAverage

#print axioms Green74AffineChartAverage.per_site
#print axioms Green74AffineChartAverage.chart
