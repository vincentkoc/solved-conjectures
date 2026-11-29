import Erdos478FixedPointAverages
import Mathlib.Tactic

/-! Derangement proportions for arbitrary transitive root actions. -/
namespace Arxiv.«2211.10788».RootObstruction
open Erdos478.FrobeniusCounts MulAction Finset
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

theorem mean_fixed (Y : Type*) [Fintype Y] [MulAction G Y] :
    uniform G (fun g => (fixedCount Y g : ℝ)) = Nat.card (orbitRel.Quotient G Y) := by
  classical
  let Ω := orbitRel.Quotient G Y
  let : Fintype Ω := Fintype.ofFinite Ω
  let (g : G) : Fintype (fixedBy Y g) := Fintype.ofFinite _
  change (∑ g : G, (fixedCount Y g : ℝ)) / Fintype.card G = _
  apply (div_eq_iff (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero : Fintype.card G ≠ 0))).mpr
  rw [← Nat.cast_sum, ← Nat.cast_mul]
  exact_mod_cast (by simpa only [fixedCount,Nat.card_eq_fintype_card] using
    sum_card_fixedBy_eq_card_orbits_mul_card_group G Y :
    (∑ g : G, fixedCount Y g) = Nat.card Ω * Fintype.card G)

theorem mean_fixed_transitive (Y : Type*) [Fintype Y] [Nonempty Y] [MulAction G Y]
    (tr : ∀ x y : Y, ∃ g : G, g • x = y) :
    uniform G (fun g => (fixedCount Y g : ℝ)) = 1 := by
  let : Nonempty (orbitRel.Quotient G Y) :=
    ⟨Quotient.mk _ (Classical.choice (inferInstance : Nonempty Y))⟩
  let : Subsingleton (orbitRel.Quotient G Y) := ⟨fun a b => Quotient.inductionOn₂ a b
    (fun x y => Quotient.sound ((orbitRel_apply ..).mpr (mem_orbit_iff.mpr (tr y x))))⟩
  rw [mean_fixed,Nat.card_unique,Nat.cast_one]

omit [Fintype G] in
theorem fixed_prod (Y Z : Type*) [Fintype Y] [Fintype Z] [MulAction G Y] [MulAction G Z] (g : G) :
    fixedCount (Y × Z) g = fixedCount Y g * fixedCount Z g := by
  let e : fixedBy (Y × Z) g ≃ (fixedBy Y g × fixedBy Z g) :=
    { toFun := fun x => (⟨x.val.1,congrArg Prod.fst (mem_fixedBy.mp x.prop)⟩,
                         ⟨x.val.2,congrArg Prod.snd (mem_fixedBy.mp x.prop)⟩)
      invFun := fun z => ⟨(z.1.val,z.2.val),Prod.ext z.1.prop z.2.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

theorem square_mean_lower (Y : Type*) [Fintype Y] [Nontrivial Y] [MulAction G Y] :
    2 ≤ uniform G (fun g => (fixedCount Y g : ℝ)^2) := by
  classical
  obtain ⟨x,y,ne⟩ := exists_pair_ne Y
  let Ω := orbitRel.Quotient G (Y × Y)
  let : Fintype Ω := Fintype.ofFinite _
  have diff : (Quotient.mk (orbitRel G (Y × Y)) (x,x)) ≠ Quotient.mk _ (x,y) := by
    intro h
    obtain ⟨g,hg⟩ := mem_orbit_iff.mp ((orbitRel_apply ..).mp (Quotient.exact h.symm))
    exact ne ((congrArg Prod.fst hg).symm.trans (congrArg Prod.snd hg))
  let : Nontrivial Ω := ⟨⟨_,_,diff⟩⟩
  have bound : 2 ≤ Nat.card Ω := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance)
  have eq : uniform G (fun g => (fixedCount Y g : ℝ)^2) = Nat.card Ω := by
    convert mean_fixed (G:=G) (Y × Y) using 1
    congr 1
    funext g
    rw [fixed_prod,Nat.cast_mul,pow_two]
  rw [eq]
  exact_mod_cast bound

omit [Group G] in
theorem uniform_le {w v : G → ℝ} (h : ∀ g, w g ≤ v g) : uniform G w ≤ uniform G v := by
  have pos := uniform_nonneg (G:=G) (w:=v-w) (fun g => sub_nonneg.mpr (h g))
  rwa [map_sub,sub_nonneg] at pos

/-- At least the reciprocal of the degree of a nontrivial transitive action
is fixed-point-free. The second moment counts diagonal and off-diagonal orbits. -/
theorem transitive_derangement_bound (Y : Type*) [Fintype Y] [Nontrivial Y] [MulAction G Y]
    (tr : ∀ x y : Y, ∃ g : G, g • x = y) :
    1 ≤ (Fintype.card Y : ℝ) * uniform G (fun g => if fixedCount Y g = 0 then 1 else 0) := by
  let m : ℝ := Fintype.card Y
  let a (g : G) := (fixedCount Y g : ℝ)
  let b (g : G) := (fixedCount Y g : ℝ)^2
  let z (g : G) : ℝ := if fixedCount Y g=0 then 1 else 0
  let u (_ : G) : ℝ := 1
  have point (g : G) : (b-(m+1) • a+m • u) g ≤ (m • z) g := by
    simp only [b,a,u,z,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hx : fixedCount Y g=0
    · simp [hx]
    rw [if_neg hx]
    have lo : (1:ℝ) ≤ fixedCount Y g := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
    have hi : (fixedCount Y g : ℝ) ≤ m := by
      change (Nat.card (fixedBy Y g) : ℝ) ≤ (Fintype.card Y : ℝ)
      exact_mod_cast (Nat.card_le_card_of_injective (Subtype.val : fixedBy Y g → Y)
        Subtype.val_injective).trans_eq Nat.card_eq_fintype_card
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]
  have h := uniform_le point
  have first : uniform G a=1 := mean_fixed_transitive Y tr
  have second : 2≤uniform G b := square_mean_lower Y
  have one : uniform G u=1 := uniform_one G
  rw [map_add,map_sub,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,first,one] at h
  change 1≤m*uniform G z
  linarith

#print axioms transitive_derangement_bound
end
end Arxiv.«2211.10788».RootObstruction
