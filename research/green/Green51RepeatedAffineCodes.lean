import Green51Hadamard
import Mathlib.Logic.Equiv.Sum

/-! # Constant-weight binary codes with a distinguished all-one word -/

open Finset Green50Downsets Green50Sharp Green51Hadamard
open scoped Classical
namespace Green51RepeatedAffineCodes
local notation "F" => ZMod 2

theorem uniform_columns {U : Type*} [AddCommGroup U] [Module F U] [Fintype U]
    {n : ℕ} (col : Fin n → Module.Dual F U)
    (balanced : ∀ x : U, x ≠ 0 → 2 * (univ.filter (fun i => col i x ≠ 0)).card = n)
    (f : Module.Dual F U) :
    Fintype.card U * (univ.filter (fun i => col i = f)).card = n := by
  classical
  let I (x : U) : ℤ := ∑ i, sign (col i x)
  have vanish (x : U) (hx : x ≠ 0) : I x = 0 := by
    have term (i : Fin n) : sign (col i x) = 1 - (if col i x ≠ 0 then (2 : ℤ) else 0) := by
      by_cases h : col i x = 0 <;> simp [sign,h]
    have eq : I x = (n : ℤ) - 2 * (univ.filter (fun i => col i x ≠ 0)).card := by
      simp_rw [I,term]
      simp [sum_sub_distrib,sum_ite,mul_comm]
    have h := balanced x hx
    omega
  have flip (i : Fin n) : col i + f = 0 ↔ col i = f := by
    constructor
    · intro h
      exact add_right_cancel (h.trans (ZModModule.add_self f).symm)
    · rintro h
      rw [h, ZModModule.add_self]
  have transform : (∑ x : U, I x * sign (f x)) =
      (Fintype.card U : ℤ) * (univ.filter (fun i => col i = f)).card := by
    simp only [I,sum_mul,←sign_add,←LinearMap.add_apply]
    rw [sum_comm]
    simp_rw [character_sum,flip]
    simp [sum_ite,mul_comm]
  have values (x : U) : I x * sign (f x) = if x = 0 then (n : ℤ) else 0 := by
    by_cases h : x = 0
    · subst x; simp [I,sign]
    · simp [h,vanish x h]
  simp_rw [values] at transform
  simp only [sum_ite_eq', mem_univ, if_true] at transform
  exact_mod_cast transform.symm

private def base {n : ℕ} (o : Fin n) (C : Submodule F (Cube n)) : Submodule F C :=
  ((LinearMap.proj o).comp C.subtype).ker

private theorem base_dimension {n : ℕ} (o : Fin n) (C : Submodule F (Cube n))
    (ones : (fun _ => 1) ∈ C) :
    1 + Module.finrank F (base o C) = Module.finrank F C := by
  let f : C →ₗ[F] F := (LinearMap.proj o).comp C.subtype
  have onto : Function.Surjective f := by
    intro t
    refine ⟨t • (⟨fun _ => 1,ones⟩ : C), ?_⟩
    rw [map_smul]
    change t * 1 = t
    exact mul_one t
  have rank := f.finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_self] at rank

/-- A word vanishing at the distinguished coordinate has weight half the length
unless it is zero, by adding the all-one word. -/
private theorem balanced_base {n : ℕ} (o : Fin n) (C : Submodule F (Cube n))
    (ones : (fun _ => 1) ∈ C) (dist : ∀ x:C, x ≠ 0 → n ≤ 2 * (supp x.val).card)
    (x : base o C) (non : x ≠ 0) : 2 * (supp x.val.val).card = n := by
  let O : C := ⟨_,ones⟩
  have nz : x.val + O ≠ 0 := by
    intro z
    have eq := add_right_cancel (z.trans (ZModModule.add_self O).symm)
    have same := congrArg (fun w:C => w.val o) eq
    have low : x.val.val o = 0 := x.property
    change x.val.val o = 1 at same
    exact zero_ne_one (low.symm.trans same)
  have comp : supp (x.val + O).val = (supp x.val.val)ᶜ := by
    ext i
    change i ∈ supp (x.val.val + (fun _ => (1 : F))) ↔ _
    rcases (show ∀ a : F, a = 0 ∨ a = 1 from by decide) (x.val.val i) with h|h <;>
      simp [supp,h,show (1:F)+1=0 by decide]
  have lo := dist x.val (fun z => non (Subtype.ext z))
  have hi := dist (x.val+O) nz
  rw [comp,card_compl,Fintype.card_fin] at hi
  have bound := (supp x.val.val).card_le_univ
  rw [Fintype.card_fin] at bound
  omega

/-- The number of coordinate patterns on the zero-coordinate subcode divides
the length. Equivalently, every pattern occurs with the same multiplicity. -/
theorem pattern_divisor {n : ℕ} (o : Fin n) (C : Submodule F (Cube n))
    (ones : (fun _ => 1) ∈ C) (dist : ∀ x:C, x ≠ 0 → n ≤ 2 * (supp x.val).card) :
    2 ^ (Module.finrank F C - 1) ∣ n := by
  classical
  let U := base o C
  let a (i : Fin n) : Module.Dual F U := ((LinearMap.proj i).comp C.subtype).comp U.subtype
  have eq := uniform_columns a (fun x h => balanced_base o C ones dist x h) 0
  have dimension := base_dimension o C ones
  have dim : Module.finrank F C - 1 = Module.finrank F U := by dsimp only [U]; omega
  rw [Module.card_eq_pow_finrank (K:=F), ZMod.card] at eq
  exact ⟨_,dim ▸ eq.symm⟩

private theorem extend_base {n : ℕ} (o : Fin n) (C D : Submodule F (Cube n))
    (onesC : (fun _ => 1) ∈ C) (onesD : (fun _ => 1) ∈ D) (σ : Equiv.Perm (Fin n))
    (move : ∀ x : base o C, (fun i => x.val.val (σ i)) ∈ D)
    (z : Cube n) (cz : z ∈ C) : (fun i => z (σ i)) ∈ D := by
  let k : Cube n := fun _ => z o
  have const_mem (S : Submodule F (Cube n)) (ones : (fun _ => 1) ∈ S) : k ∈ S := by
    convert S.smul_mem (z o) ones using 1
    funext i
    change z o = z o * 1
    exact (mul_one _).symm
  let t : C := ⟨z+k, C.add_mem cz (const_mem C onesC)⟩
  have zero : t ∈ base o C := by
    change z o + z o = 0
    exact ZModModule.add_self _
  have both := D.add_mem (move ⟨t,zero⟩) (const_mem D onesD)
  convert both using 1
  funext i
  change z (σ i) = (z (σ i)+z o)+z o
  rw [add_assoc,ZModModule.add_self,add_zero]

/-- Binary linear codes containing the all-one word and having relative distance at
least one half are permutation equivalent as soon as their dimensions agree. -/
theorem permutation {n : ℕ} (o : Fin n) (C D : Submodule F (Cube n))
    (onesC : (fun _ => 1) ∈ C) (onesD : (fun _ => 1) ∈ D)
    (distC : ∀ x:C, x ≠ 0 → n ≤ 2 * (supp x.val).card)
    (distD : ∀ x:D, x ≠ 0 → n ≤ 2 * (supp x.val).card)
    (dim : Module.finrank F C = Module.finrank F D) :
    ∃ σ : Equiv.Perm (Fin n), ∀ z : Cube n, z ∈ C ↔ (fun i => z (σ i)) ∈ D := by
  classical
  let U := base o C
  let V := base o D
  have dims : Module.finrank F U = Module.finrank F V := by
    have hc := base_dimension o C onesC
    have hd := base_dimension o D onesD
    dsimp only [U,V]
    omega
  let e : U ≃ₗ[F] V := LinearEquiv.ofFinrankEq U V dims
  let a (i : Fin n) : Module.Dual F U := ((LinearMap.proj i).comp C.subtype).comp U.subtype
  let b (i : Fin n) : Module.Dual F U := (((LinearMap.proj i).comp D.subtype).comp V.subtype).comp e.toLinearMap
  have am (f : Module.Dual F U) := uniform_columns a (fun x h => balanced_base o C onesC distC x h) f
  have bm (f : Module.Dual F U) := uniform_columns b (fun x h =>
    balanced_base o D onesD distD (e x) (fun z => h (e.injective (z.trans (map_zero e).symm)))) f
  have fibers (f : Module.Dual F U) : Fintype.card {i // b i = f} = Fintype.card {i // a i = f} := by
    have eq := Nat.eq_of_mul_eq_mul_left Fintype.card_pos ((bm f).trans (am f).symm)
    simpa only [Fintype.card_subtype] using eq
  let equiv (f : Module.Dual F U) := Fintype.equivOfCardEq (fibers f)
  let σ := Equiv.ofFiberEquiv equiv
  have relates (x : U) : (fun i => x.val.val (σ i)) = (e x).val.val := by
    funext i
    exact LinearMap.congr_fun (Equiv.ofFiberEquiv_map equiv i) x
  refine ⟨σ, fun z => ⟨extend_base o C D onesC onesD σ (fun x => (relates x).symm ▸ (e x).val.property) z, ?_⟩⟩
  intro dz
  have inv (y : V) : (fun i => y.val.val (σ.symm i)) ∈ C := by
    obtain ⟨x,rfl⟩ := e.surjective y
    convert x.val.property using 1
    funext i
    exact (congrFun (relates x) (σ.symm i)).symm.trans (by simp)
  simpa only [Equiv.apply_symm_apply] using extend_base o D C onesD onesC σ.symm inv _ dz

end Green51RepeatedAffineCodes
#print axioms Green51RepeatedAffineCodes.uniform_columns
#print axioms Green51RepeatedAffineCodes.permutation
#print axioms Green51RepeatedAffineCodes.pattern_divisor
