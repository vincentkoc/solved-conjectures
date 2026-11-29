import Green33DilatedFrequencies

/-! Transfer of shifted correlations to the upper atom in the two regular size classes. -/
namespace Green33DilatedProfile
open Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def upperPairs (f : G → ℕ) (r : ℕ) (v : G) : ℕ :=
  (univ.filter (fun z => f z = r+3 ∧ f (z+v) = r+3)).card

omit [DecidableEq G] in
private theorem translate_sum (g : G → ℝ) (v : G) : (∑ z, g (z+v)) = ∑ z, g z :=
  Fintype.sum_equiv (Equiv.addRight v) _ _ (fun _ => rfl)

private theorem integer_gap (a b : ℕ) : |(a:ℝ)-b| ≤ ((a:ℝ)-b)^2 := by
  rcases lt_trichotomy a b with h|h|h
  · have diff : (a:ℝ)+1 ≤ b := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    nlinarith only [mul_nonneg (show 0 ≤ (b:ℝ)-a by linarith) (show 0 ≤ (b:ℝ)-a-1 by linarith)]
  · simp [h]
  · have diff : (b:ℝ)+1 ≤ a := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    nlinarith only [mul_nonneg (show 0 ≤ (a:ℝ)-b by linarith) (show 0 ≤ (a:ℝ)-b-1 by linarith)]

omit [DecidableEq G] in
/-- Uniform transfer bound for every shift. The loss is the squared error
from replacing the histogram by its two integer levels. -/
theorem atom_pair_budget (f : G → ℕ) (r : ℕ) (low : r ≤ 1) (v : G) :
    |(∑ z, (f (z+v):ℝ)*f z) -
      ((r:ℝ)^2*Fintype.card G + 6*r*((univ.filter (fun z => f z=r+3)).card:ℝ) +
        9*(upperPairs f r v:ℝ))| ≤
      9 * ∑ z, ((f z:ℝ)-r-(if f z=r+3 then 3 else 0))^2 := by
  let I (z:G) : ℝ := if f z=r+3 then 1 else 0
  let b (z:G) : ℝ := r+3*I z
  let e (z:G) : ℝ := (f z:ℝ)-b z
  have eb (z:G) : |e z| ≤ (e z)^2 := by
    dsimp only [e,b,I];split_ifs
    · simpa only [Nat.cast_add,Nat.cast_ofNat,mul_one] using integer_gap (f z) (r+3)
    · simpa using integer_gap (f z) r
  have b0 (z:G) : 0≤b z := by dsimp [b,I];split_ifs <;> positivity
  have b4 (z:G) : b z≤4 := by
    have h : (r:ℝ)≤1 := by exact_mod_cast low
    dsimp [b,I];split_ifs <;> linarith
  have diff (z:G) : |(f (z+v):ℝ)*f z-b (z+v)*b z| ≤ (9/2:ℝ)*(e (z+v)^2+e z^2) := by
    have eq : (f (z+v):ℝ)*f z-b (z+v)*b z=
        b (z+v)*e z+e (z+v)*b z+e (z+v)*e z := by dsimp [e];ring
    have cross : 2*(|e (z+v)| * |e z|) ≤ e (z+v)^2+e z^2 := by
      nlinarith only [sq_nonneg (|e (z+v)| - |e z|),sq_abs (e (z+v)),sq_abs (e z)]
    rw [eq]
    calc
      _ ≤ (|b (z+v)*e z| + |e (z+v)*b z|)+|e (z+v)*e z| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ _ := by
        simp only [abs_mul,abs_of_nonneg (b0 (z+v)),abs_of_nonneg (b0 z)]
        nlinarith only [cross,mul_le_mul_of_nonneg_right (b4 (z+v)) (abs_nonneg (e z)),
          mul_le_mul_of_nonneg_left (b4 z) (abs_nonneg (e (z+v))),eb z,eb (z+v)]
  have cnt (p:G→Prop) [DecidablePred p] : (∑ z,if p z then (1:ℝ) else 0)=(univ.filter p).card := by
    rw [←sum_filter];simp
  have both : (∑ z, I (z+v)*I z)=(upperPairs f r v:ℝ) := by
    rw [upperPairs,←cnt];apply sum_congr rfl;intro z _
    dsimp only [I];split_ifs <;> simp_all
  have prod (z:G) : b (z+v)*b z=(r:ℝ)^2+3*r*I (z+v)+3*r*I z+9*(I (z+v)*I z) := by dsimp [b];ring
  have total : (∑ z, b (z+v)*b z)=(r:ℝ)^2*Fintype.card G +
       6*r*((univ.filter (fun z => f z=r+3)).card:ℝ)+9*upperPairs f r v := by
    simp only [prod,sum_add_distrib,←mul_sum,translate_sum,both,sum_const,card_univ,nsmul_eq_mul]
    rw [show (∑ z,I z)=((univ.filter (fun z=>f z=r+3)).card:ℝ) from cnt _]
    ring
  have rem (z:G) : e z = (f z:ℝ)-r-(if f z=r+3 then 3 else 0) := by
    dsimp [e,b,I];split_ifs <;> ring
  rw [←total,←sum_sub_distrib]
  calc
    _ ≤ ∑ z, |(f (z+v):ℝ)*f z-b (z+v)*b z| := abs_sum_le_sum_abs _ _
    _ ≤ _ := (sum_le_sum (fun z _=>diff z)).trans_eq (by
      rw [←mul_sum,sum_add_distrib,translate_sum (fun z=>e z^2) v]
      simp only [rem];ring)

#print axioms atom_pair_budget
end Green33DilatedProfile
