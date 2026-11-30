import Green51VulnerableRootSets
import Green51PlantAnyAffineFlat

/-! # The number of additions needed to plant a flat in a uniform square-root sumset -/

open scoped Pointwise

open Finset Green53BasisHoles Green51RectangularGraphFlats Green51UniformSliceFlatLaw
namespace Green51PlantedSumsetFlats
open scoped Classical Pointwise
local notation "F" => ZMod 2

theorem slice_resilience {n m s : ℕ} (large : 2^40 ≤ n) (span : n ≤ 2*m+1) (lower : m ≤ n)
    (size : 2^n=2^m*s) :
    ((vulnerable n s).card:ℝ)/((2^n).choose s:ℝ) ≤ ((2:ℝ)^(n+m))⁻¹ := by
  classical
  have posm : 0< m := by omega
  have cV : Fintype.card (Cube n) = 2^n := by simp [Cube,Fintype.card_pi]
  have cY : Fintype.card (Cube m) = 2^m := by simp [Cube,Fintype.card_pi]
  have two : 2 ≤ Fintype.card (Cube m) := by rw [cY];exact Nat.le_self_pow (by omega : m≠0) 2
  have cond := uniform_conditioning (0:Cube m) s
    (fun B : Finset (Cube n) => can_plant B (plant_dim n) (safe_insertions (plant_dim n))) two (by rwa [cV,cY])
  change (Fintype.card (Cube m))^(Fintype.card (Cube n))*(vulnerable n s).card ≤
    (Fintype.card (Cube n)+1)*(Fintype.card (Cube n)).choose s*(patchable_codes n m).card at cond
  have choosep : 0<(2^n).choose s := Nat.choose_pos (by
    have h := Nat.le_mul_of_pos_left s (pow_pos (by decide : 0<2) m);omega)
  have cond' : ((vulnerable n s).card:ℝ)/((2^n).choose s:ℝ) ≤ ((2:ℝ)^n+1)*code_share (patchable_codes n m) := by
    unfold code_share
    rw [←mul_div_assoc,div_le_div_iff₀ (by exact_mod_cast choosep) (by positivity)]
    rw [cV] at cond ⊢
    push_cast
    exact_mod_cast (show (vulnerable n s).card*Fintype.card (Cube m)^(2^n) ≤
      ((2^n+1)*(patchable_codes n m).card)*(2^n).choose s by nlinarith only [cond])
  have bound := flat_union_tail large span lower
  have cp : 0 ≤ code_share (patchable_codes n m) := by unfold code_share;positivity
  apply cond'.trans
  rw [←one_div,le_div_iff₀ (by positivity)]
  have c : (2:ℝ)^n+1 ≤ 2*(2:ℝ)^n := by have h : (1:ℝ)≤2^n := one_le_pow₀ (by norm_num);linarith
  have fac : ((2:ℝ)^n+1)*2^(n+m)*3 ≤ 2^(2*n+m+3) := calc
    _ ≤ (2*(2:ℝ)^n)*2^(n+m)*3 := by gcongr
    _ ≤ (2:ℝ)^(n+(n+m)+3) := by
      rw [pow_add (2:ℝ) (n+(n+m)) 3,pow_add (2:ℝ) n (n+m)]
      nlinarith only [mul_nonneg (show 0≤(2:ℝ)^n by positivity) (show 0≤(2:ℝ)^(n+m) by positivity)]
    _ = _ := by congr 1;omega
  have h := (mul_le_mul_of_nonneg_right fac cp).trans bound
  nlinarith only [h]

theorem planting_rate {n : ℕ} (large : 2^40 ≤ n) :
    ((vulnerable n (2^((n+1)/2))).card:ℝ)/((2^n).choose (2^((n+1)/2)):ℝ) ≤ ((2:ℝ)^(n+n/2))⁻¹ := by
  apply slice_resilience (m:=n/2) large (by omega) (by omega)
  rw [←pow_add];congr 1;omega

noncomputable def minimum_additions {n : ℕ} (A : Finset (Cube n)) (k : ℕ) :=
  sInf {u : ℕ | can_plant A k u}

theorem minimum_window {n : ℕ} (large : 2^40 ≤ n) (A : Finset (Cube n)) (sz : A.card=2^((n+1)/2))
    (outside : A∉vulnerable n (2^((n+1)/2))) :
    safe_insertions (plant_dim n) < minimum_additions A (plant_dim n) ∧
      minimum_additions A (plant_dim n) ≤ arms_budget (plant_dim n) := by
  let k := plant_dim n
  have p := (planting_parameters n (n/2) large (by omega) (by omega)).1
  obtain ⟨H,dim⟩ := available_flat (show k≤n by change plant_dim n≤n;omega)
  obtain ⟨R,rc,cover⟩ := plant_prescribed A H dim 0
  have witness : can_plant A k (arms_budget k) := ⟨R,rc,H,0,dim.ge,cover⟩
  let values := {u : ℕ | can_plant A k u}
  have non : values.Nonempty := ⟨_,witness⟩
  have at_min := Nat.sInf_mem non
  obtain ⟨S,sc,W,v,wr,h⟩ := at_min
  have incl : A∈(univ : Finset (Cube n)).powersetCard (2^((n+1)/2)) := mem_powersetCard.mpr ⟨subset_univ _,sz⟩
  refine ⟨?_,Nat.sInf_le witness⟩
  by_contra! smaller
  exact outside (mem_filter.mpr ⟨incl,S,sc.trans smaller,W,v,wr,h⟩)

end Green51PlantedSumsetFlats

#print axioms Green51PlantedSumsetFlats.slice_resilience
#print axioms Green51PlantedSumsetFlats.planting_rate
#print axioms Green51PlantedSumsetFlats.minimum_additions
#print axioms Green51PlantedSumsetFlats.minimum_window
