import Green51GraphOmittedTotals
import Green51AvoidanceNormalization
import Green51BalancedGraphSamples

/-! # Exact variance of double density on the original graph probability space -/

open scoped Pointwise

open Finset Green51TypicalGraphDoubles Green51SparseFlatMatchings
namespace Green51GraphDoubleCovariance
open scoped Classical Pointwise
local notation "F" => ZMod 2
variable {V X Y : Type*} [Fintype V] [AddCommGroup V] [DecidableEq V]
  [Fintype X] [AddCommGroup X] [Module F X]
  [Fintype Y] [AddCommGroup Y] [Module F Y] [DecidableEq Y]

noncomputable def density_variance (E : V≃+X×Y) : ℝ :=
  (∑ f : X→Y, (density E.toEquiv f-mean_density (Fintype.card X) (Fintype.card Y))^2)/
    (Fintype.card Y:ℝ)^Fintype.card X

theorem unscaled_variance (E : V≃+X×Y) :
    density_variance E=(∑ f : X→Y, (((sample E.toEquiv f+sample E.toEquiv f).card:ℝ)-
        mean_total (Fintype.card X) (Fintype.card Y))^2)/
      (((Fintype.card X:ℝ)*Fintype.card Y)^2*(Fintype.card Y:ℝ)^Fintype.card X) := by
  unfold density_variance density mean_density
  simp only [←sub_div,div_pow,←sum_div,div_div]

theorem graph_covariance (E : V≃+X×Y) (r : ℕ) (shape : Fintype.card X=4*r) (hq : 2≤Fintype.card Y) :
    (Fintype.card Y:ℝ)^2*density_variance E =
      normalized_variance (Fintype.card X) (Fintype.card Y)
        (one_miss (Fintype.card Y) r) (same_miss (Fintype.card Y) r) (cross_miss (Fintype.card Y) r) := by
  let s := Fintype.card X
  let q := Fintype.card Y
  have pos : 0< s := Fintype.card_pos
  have large : 2≤ s := by change s=4*r at shape;omega
  have hr : s/4=r := by change s=4*r at shape;omega
  have dh : diagonal_total s q=(q:ℝ)^s*(q*(one_miss q r+(q-1)*same_miss q r)) := by
    change s=4*r at shape;rw [shape];exact diagonal_probability q r hq
  have bh : ((proper_squares Y).card:ℝ)^(s/4)=(q:ℝ)^s*cross_miss q r := by
    rw [hr,show s=4*r from shape];exact square_probability q r hq rfl
  have ch := expected_loss s q r shape
  rw [unscaled_variance,graph_variance_sum E hq]
  change (q:ℝ)^2*(_/(((s:ℝ)*q)^2*(q:ℝ)^s))=normalized_variance s q _ _ _
  change (q:ℝ)^2*((((s-1:ℕ):ℝ)*(diagonal_total s q+((s-2:ℕ):ℝ)*(q:ℝ)^2*((proper_squares Y).card:ℝ)^(s/4))-
      (q:ℝ)^s*(1+((s-1:ℕ):ℝ)*q-mean_total s q)^2)/_)=_
  rw [Nat.cast_sub (by omega : 1≤ s),Nat.cast_sub large,Nat.cast_one,Nat.cast_ofNat]
  rw [Nat.cast_sub (by omega : 1≤ s),Nat.cast_one] at ch
  exact normal_form (by exact_mod_cast pos.ne') (by exact_mod_cast (by omega : q≠0))
    (by positivity) dh bh ch

end Green51GraphDoubleCovariance

#print axioms Green51GraphDoubleCovariance.density_variance
#print axioms Green51GraphDoubleCovariance.unscaled_variance
#print axioms Green51GraphDoubleCovariance.graph_covariance
