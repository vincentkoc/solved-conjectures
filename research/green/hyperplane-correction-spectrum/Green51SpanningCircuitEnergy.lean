import Green51RareCircuitEnergy

/-! # Fourier mass on the singleton patterns of a spanning binary circuit -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularHyperplanes Green53ParityThreshold Module
open scoped Classical
namespace Green51CircuitQuantization

noncomputable def total {h : ℕ} (A C : Finset (Cube h)) : ℕ := ∑ d∈C, (errors A d 1).card

theorem single_energy {h : ℕ} (A C : Finset (Cube h)) (full : Submodule.span F (C : Set (Cube h))=⊤)
    {M : ℕ} (cap : ∀ d∈C, (errors A d 1).card≤M) :
    ∑ χ∈univ.filter (fun χ : Dual F (Cube h) => (zeros C χ).card=1), (coefficient (signOf A) χ)^2 ≤
      (M:ℝ)*total A C := by
  let w (χ : Dual F (Cube h)) := (coefficient (signOf A) χ)^2
  let fiber (d : Cube h) := univ.filter (fun χ : Dual F (Cube h) => zeros C χ={d})
  have one (d : Cube h) : (fiber d).card≤1 := by
    have f := fiber_bound C {d}
    rw [full,finrank_top,finrank_fin_fun,Nat.sub_self,pow_zero] at f
    exact f
  have part (χ : Dual F (Cube h)) : (if (zeros C χ).card=1 then w χ else 0) ≤
      ∑ d∈C, if χ∈fiber d then w χ else 0 := by
    split_ifs with yes
    · obtain ⟨d,hd⟩ := card_eq_one.mp yes
      have mem : d∈zeros C χ := hd ▸ mem_singleton_self _
      have hdC := (mem_filter.mp mem).1
      have inside : χ∈fiber d := mem_filter.mpr ⟨mem_univ _,hd⟩
      have key := single_le_sum (s:=C) (f:=fun d => if χ∈fiber d then w χ else 0)
        (fun d _ => by split_ifs <;> first | exact sq_nonneg _ | exact le_rfl) hdC
      simpa only [if_pos inside] using key
    · exact sum_nonneg fun _ _ => by split_ifs <;> first | exact sq_nonneg _ | exact le_rfl
  have local_mass (d : Cube h) (hd : d∈C) :
      ∑ χ, (if χ∈fiber d then w χ else 0) ≤ (M:ℝ)*(errors A d 1).card := by
    rw [←sum_filter]
    have bound (χ : Dual F (Cube h)) (inside : χ∈fiber d) :
        w χ ≤ (M:ℝ)*(errors A d 1).card := by
      have eq := (mem_filter.mp inside).2
      have mem : d∈zeros C χ := eq ▸ mem_singleton_self _
      have ha := coefficient_bound A (mem_filter.mp mem).2
      have hb : |coefficient (signOf A) χ| ≤ M := ha.trans (by exact_mod_cast cap d hd)
      dsimp [w]
      rw [←sq_abs,pow_two]
      exact mul_le_mul hb ha (abs_nonneg _) (Nat.cast_nonneg _)
    have f : univ.filter (fun χ => χ∈fiber d)=fiber d := by ext χ;simp
    rw [f]
    calc
      _ ≤ ∑ _χ∈fiber d, (M:ℝ)*(errors A d 1).card := sum_le_sum bound
      _ ≤ (M:ℝ)*(errors A d 1).card := by
        rw [sum_const,nsmul_eq_mul]
        have c : ((fiber d).card:ℝ)≤1 := by exact_mod_cast one d
        simpa using mul_le_mul_of_nonneg_right c (by positivity : 0≤(M:ℝ)*(errors A d 1).card)
  rw [sum_filter]
  calc
    _ ≤ ∑ χ, ∑ d∈C, if χ∈fiber d then w χ else 0 := sum_le_sum (fun χ _ => part χ)
    _ = ∑ d∈C, ∑ χ, if χ∈fiber d then w χ else 0 := sum_comm
    _ ≤ ∑ d∈C, (M:ℝ)*(errors A d 1).card := sum_le_sum local_mass
    _ = _ := by simp [total,mul_sum]

end Green51CircuitQuantization

#print axioms Green51CircuitQuantization.total
#print axioms Green51CircuitQuantization.single_energy
