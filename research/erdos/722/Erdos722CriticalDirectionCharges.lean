import Erdos722FixedTraceCharges
import Mathlib.Data.Nat.Choose.Bounds

/-! Converting polynomial counts in a row of forbidden images to the local lemma budget. -/
namespace Erdos722.CriticalDirections
open Finset Equiv SubsystemPacking
open scoped Classical
noncomputable section

def binomialFactor (K : ℕ) := 2^K * K.factorial

theorem binomialFactor_pos (K : ℕ) : 0 < binomialFactor K := by
  unfold binomialFactor
  positivity

theorem scaled_choose {K v d : ℕ} (hd : d≤K) (large : 2*K≤v) :
    v^d ≤ binomialFactor K * v.choose d := by
  have lo : v ≤ 2*(v+1-d) := by omega
  have fac := Nat.pow_sub_le_descFactorial v d
  rw [Nat.descFactorial_eq_factorial_mul_choose] at fac
  calc
    _ ≤ (2*(v+1-d))^d := Nat.pow_le_pow_left lo _
    _ = 2^d*(v+1-d)^d := mul_pow ..
    _ ≤ 2^K*(d.factorial*v.choose d) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd) fac
    _ ≤ binomialFactor K * v.choose d := by
      unfold binomialFactor
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.factorial_le hd))

private theorem many_targets {K v d : ℕ} (hd : d≤K) (pos : 1≤d) (large : 2*K≤v)
    (room : 3*binomialFactor K≤v) : 2<v.choose d := by
  have sp := scaled_choose hd large
  have e := binomialFactor_pos K
  have vp : 1≤v := by omega
  have vp' : v≤v^d := by simpa using Nat.pow_le_pow_right vp pos
  by_contra! bad
  have small := Nat.mul_le_mul_left (binomialFactor K) bad
  omega

theorem row_product_weight {K v d a b M : ℕ} (hd : d≤K) (pos : 1≤d) (large : 2*K≤v)
    (room : 3*binomialFactor K≤v) (h : a*b ≤ M*v^(d-1)) :
    (a:ℝ)*b*(v.choose d : ℝ)⁻¹ ≤ (M:ℝ)*binomialFactor K / v := by
  have cm := many_targets hd pos large room
  have vp : 0<v := by have := binomialFactor_pos K; omega
  have p : a*b*v ≤ M*(binomialFactor K * v.choose d) := by
    calc
      _ ≤ M*v^(d-1)*v := Nat.mul_le_mul_right _ h
      _ = M*v^d := by rw [Nat.mul_assoc,←pow_succ, Nat.sub_add_cancel pos]
      _ ≤ _ := Nat.mul_le_mul_left _ (scaled_choose hd large)
  rw [←div_eq_mul_inv,div_le_div_iff₀ (by exact_mod_cast (show 0<v.choose d by omega))
    (by exact_mod_cast vp)]
  simpa only [Nat.cast_mul,mul_assoc] using (show ((a*b*v:ℕ):ℝ) ≤
    ((M*(binomialFactor K * v.choose d):ℕ):ℝ) by exact_mod_cast p)

variable {X L : Type*} [Fintype X] [DecidableEq X] [Fintype L]
omit [Fintype X] in
private theorem pointCount_subtype (A : Finset (Finset X)) (x : X) :
    pointCount (fun a : A => a.val) x = (A.filter (fun U => x∈U)).card := by
  unfold pointCount
  rw [← card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext U
  simp [and_comm]

theorem exists_avoiding_counted_rows (A B : L → Finset (Finset X)) (d : L → ℕ)
    (K M : ℕ) (size : ∀ l,1≤d l ∧ d l≤K) (large : 2*K≤Fintype.card X)
    (room : 3*binomialFactor K≤Fintype.card X)
    (budget : 8*K*Fintype.card L*M*binomialFactor K≤Fintype.card X)
    (ua : ∀ l,∀ a∈A l,a.card=d l) (ub : ∀ l,∀ b∈B l,b.card=d l)
    (src : ∀ l x, ((A l).filter (fun U => x∈U)).card*(B l).card ≤ M*(Fintype.card X)^(d l-1))
    (dst : ∀ l x, (A l).card*((B l).filter (fun U => x∈U)).card ≤ M*(Fintype.card X)^(d l-1)) :
    ∃ g : Perm X,∀ l,∀ a∈A l,∀ b∈B l,a.map g.toEmbedding≠b := by
  let v := Fintype.card X
  let E := binomialFactor K
  have vp : (0:ℝ)<v := by
    have ep := binomialFactor_pos K
    exact_mod_cast (show 0<Fintype.card X by omega)
  let w : ℝ := (M:ℝ)*E / v
  have source (x : X) : (∑ l, pointCount (fun a : A l => a.val) x *
      Fintype.card (B l) * rowCharge v d l) ≤ Fintype.card L*w := by
    apply le_trans (sum_le_sum (g:=fun _ => w) ?_) (by simp)
    intro l _
    rw [pointCount_subtype,Fintype.card_coe]
    exact row_product_weight (size l).2 (size l).1 large room (src l x)
  have target (x : X) : (∑ l, Fintype.card (A l) * pointCount (fun b : B l => b.val) x *
      rowCharge v d l) ≤ Fintype.card L*w := by
    apply le_trans (sum_le_sum (g:=fun _ => w) ?_) (by simp)
    intro l _
    rw [pointCount_subtype,Fintype.card_coe]
    exact row_product_weight (size l).2 (size l).1 large room (dst l x)
  obtain ⟨g,avoid⟩ := exists_avoiding_rows (fun l (a : A l) => a.val)
    (fun l (b : B l) => b.val) d (fun l a => ua l a.val a.property)
    (fun l b => ub l b.val b.property) K (Fintype.card L*w) (fun l => (size l).2)
    (fun l => by
      have c := many_targets (size l).2 (size l).1 large room
      change 2*((v.choose (d l) : ℝ))⁻¹ < 1
      rw [←div_eq_mul_inv,div_lt_iff₀ (by exact_mod_cast (show 0<v.choose (d l) by dsimp [v]; omega))]
      simpa using (show (2:ℝ)<v.choose (d l) by exact_mod_cast c))
    source target (by dsimp [w,E]; positivity) (by
      dsimp only [w,E]
      rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ vp,one_mul]
      exact_mod_cast (by simpa only [Nat.mul_assoc] using budget : 8*K*(Fintype.card L*(M*binomialFactor K))≤v))
  exact ⟨g,fun l a ha b hb => avoid l ⟨a,ha⟩ ⟨b,hb⟩⟩

#print axioms binomialFactor_pos
#print axioms scaled_choose
#print axioms row_product_weight
#print axioms exists_avoiding_counted_rows
end
end Erdos722.CriticalDirections
