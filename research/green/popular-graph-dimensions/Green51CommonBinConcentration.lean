import Green51RepeatedOutputBins
import Mathlib.Tactic

/-! # Concentration for a family of negatively correlated indicators -/

open scoped Pointwise

open Finset
namespace Green51PopularGraphDimensions
open scoped Classical
variable {W Y : Type*} [Fintype W] [Fintype Y]

noncomputable def load_count (A : Y→Finset W) (w : W) : ℝ :=
  ∑ y : Y, if w∈A y then (1:ℝ) else 0

theorem load_sum (A : Y→Finset W) {p : ℝ} (one : ∀ y, ((A y).card:ℝ)=Fintype.card W*p) :
    (∑ w, load_count A w)=(Fintype.card W:ℝ)*(Fintype.card Y*p) := by
  classical
  unfold load_count
  rw [sum_comm]
  have eq (y : Y) : (∑ w : W, if w∈A y then (1:ℝ) else 0)=Fintype.card W*p := by
    simpa using one y
  simp [eq]
  ring

theorem load_second (A : Y→Finset W) {p : ℝ} (one : ∀ y, ((A y).card:ℝ)=Fintype.card W*p)
    (two : ∀ a b, a≠b → ((A a∩A b).card:ℝ)≤Fintype.card W*p^2) :
    (∑ w, (load_count A w)^2)≤(Fintype.card W:ℝ)*((Fintype.card Y*p)^2+Fintype.card Y*p) := by
  classical
  let I := fun (w : W) (y : Y) => if w∈A y then (1:ℝ) else 0
  have pair (a b : Y) : (∑ w : W, I w a*I w b)=((A a∩A b).card:ℝ) := by
    calc
      _ = ∑ w : W, if w∈A a∩A b then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro w _
        by_cases h : w∈A a <;> simp [I,h]
      _ = _ := by
        have e : (univ.filter fun w : W => w∈A a ∧ w∈A b)=A a∩A b := by ext w;simp
        simp [e]
  have per (a b : Y) : (∑ w : W, I w a*I w b)≤Fintype.card W*p^2+(if b=a then (Fintype.card W:ℝ)*p else 0) := by
    rw [pair]
    by_cases e : b=a
    · subst b;rw [inter_self,if_pos rfl,one];nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card W)) (sq_nonneg p)]
    · simpa [e] using two a b (Ne.symm e)
  calc
    _ = ∑ a : Y, ∑ b : Y, ∑ w : W, I w a*I w b := by
      unfold load_count
      change (∑ w : W, (∑ y : Y, I w y)^2)=_
      simp_rw [sq,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]

    _ ≤ ∑ a : Y, ∑ b : Y, ((Fintype.card W:ℝ)*p^2+if b=a then (Fintype.card W:ℝ)*p else 0) :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => per a b
    _ = _ := by simp [sum_add_distrib];ring

theorem load_variance (A : Y→Finset W) {p : ℝ} (one : ∀ y, ((A y).card:ℝ)=Fintype.card W*p)
    (two : ∀ a b, a≠b → ((A a∩A b).card:ℝ)≤Fintype.card W*p^2) :
    (∑ w, (load_count A w-Fintype.card Y*p)^2)≤(Fintype.card W:ℝ)*(Fintype.card Y*p) := by
  let μ := (Fintype.card Y:ℝ)*p
  have s := load_sum A one
  have v := load_second A one two
  change (∑ w, (load_count A w-μ)^2)≤_
  simp_rw [show ∀ w, (load_count A w-μ)^2=(load_count A w)^2-2*μ*load_count A w+μ^2 by intro w;ring]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,s]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  dsimp [μ]
  linarith only [v]

theorem lower_fraction (A : Y→Finset W) {p : ℝ} (hp : 0≤p)
    (one : ∀ y, ((A y).card:ℝ)=Fintype.card W*p)
    (two : ∀ a b, a≠b → ((A a∩A b).card:ℝ)≤Fintype.card W*p^2) :
    let μ := (Fintype.card Y:ℝ)*p
    ((univ.filter fun w => load_count A w<μ/2).card:ℝ)*μ≤4*Fintype.card W := by
  classical
  dsimp only
  let μ := (Fintype.card Y:ℝ)*p
  by_cases non : μ=0
  · change _*μ≤_;rw [non,mul_zero];positivity
  have pos : 0<μ := lt_of_le_of_ne (by dsimp [μ];positivity) (Ne.symm non)
  let B := univ.filter fun w => load_count A w<μ/2
  have v := load_variance A one two
  have mg : (B.card:ℝ)*(μ/2)^2≤Fintype.card W*μ := calc
    _ = ∑ _w∈B, (μ/2)^2 := by simp
    _ ≤ ∑ w∈B, (load_count A w-μ)^2 := by
      apply sum_le_sum
      intro w hw
      have h := (mem_filter.mp hw).2
      change load_count A w<μ/2 at h
      nlinarith only [sq_nonneg (load_count A w-μ/2),mul_nonneg pos.le (sub_pos.mpr h).le]
    _ ≤ ∑ w, (load_count A w-μ)^2 := sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    _ ≤ _ := v
  change (B.card:ℝ)*μ≤4*Fintype.card W
  apply le_of_mul_le_mul_right (a:=μ) _ pos
  nlinarith only [mg]

end Green51PopularGraphDimensions

#print axioms Green51PopularGraphDimensions.load_count
#print axioms Green51PopularGraphDimensions.load_sum
#print axioms Green51PopularGraphDimensions.load_second
#print axioms Green51PopularGraphDimensions.load_variance
#print axioms Green51PopularGraphDimensions.lower_fraction
