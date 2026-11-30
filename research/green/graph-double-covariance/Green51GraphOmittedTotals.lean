import Green51MissingRowProducts
import Green51UniformMomentSum
import Green51GraphDoubleMeanSquare

/-! # The second moment of the total number of omitted output values -/

open scoped Pointwise

open Finset Green51TypicalGraphDoubles Green51SparseFlatMatchings
namespace Green51GraphDoubleCovariance
open scoped Classical Pointwise
local notation "F" => ZMod 2
variable {V X Y : Type*} [Fintype V] [AddCommGroup V] [DecidableEq V]
  [Fintype X] [AddCommGroup X] [Module F X]
  [Fintype Y] [AddCommGroup Y] [Module F Y] [DecidableEq Y]

noncomputable def loss (f : X→Y) : ℝ := ∑ a∈univ.erase (0:X), ((omitted f a).card:ℝ)

theorem sum_capacity (E : V≃+X×Y) (f : X→Y) :
    ((sample E.toEquiv f+sample E.toEquiv f).card:ℝ)+loss f=
      1+((Fintype.card X-1:ℕ):ℝ)*Fintype.card Y := by
  classical
  rw [double_as_rows E,Nat.cast_sum,←sum_erase_add _ _ (mem_univ (0:X)),zero_row,card_singleton,Nat.cast_one]
  unfold loss
  rw [add_right_comm,←sum_add_distrib]
  have hr (a : X) : ((row_values f a).card:ℝ)+((omitted f a).card:ℝ)=Fintype.card Y := by
    have eq : (row_values f a).card+(omitted f a).card=Fintype.card Y := by
      rw [omitted,card_sdiff_of_subset (subset_univ _),card_univ]
      have h := card_le_univ (row_values f a)
      omega
    exact_mod_cast eq
  simp [hr,card_erase_of_mem,add_comm]

set_option maxHeartbeats 500000 in
theorem loss_second :
    (∑ f : X→Y, (loss f)^2)=((Fintype.card X-1:ℕ):ℝ)*
      (diagonal_total (Fintype.card X) (Fintype.card Y)+((Fintype.card X-2:ℕ):ℝ)*
      (Fintype.card Y:ℝ)^2*((proper_squares Y).card:ℝ)^(Fintype.card X/4)) := by
  classical
  let S := univ.erase (0:X)
  have v := uniform_square_sum S (fun (f : X→Y) (a : X) => ((omitted f a).card:ℝ))
    (diagonal_total (Fintype.card X) (Fintype.card Y))
    ((Fintype.card Y:ℝ)^2*((proper_squares Y).card:ℝ)^(Fintype.card X/4))
    (fun a ha => same_direction (X:=X) (Y:=Y) (a:=a) (ne_of_mem_erase ha))
    (fun a ha b hb ne => by exact_mod_cast different_directions (Y:=Y) (ne_of_mem_erase ha) (ne_of_mem_erase hb) ne)
  simpa only [loss,S,card_erase_of_mem (mem_univ (0:X)),card_univ,Nat.sub_sub,Nat.reduceAdd,mul_assoc] using v

theorem centered_sum {Ω : Type*} [Fintype Ω] (f h : Ω→ℝ) (L c : ℝ) (eq : ∀ w, f w+h w=L)
    (mean : ∑ w : Ω, f w=(Fintype.card Ω:ℝ)*c) :
    (∑ w : Ω, (f w-c)^2)=(∑ w : Ω, (h w)^2)-(Fintype.card Ω:ℝ)*(L-c)^2 := by
  have e (w : Ω) : (f w-c)^2=(h w)^2+2*(L-c)*f w-(L+c)*(L-c) := by
    rw [show h w=L-f w by linarith [eq w]];ring
  simp_rw [e]
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,mean]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  ring

theorem graph_variance_sum (E : V≃+X×Y) (hq : 2≤Fintype.card Y) :
    (∑ f : X→Y, (((sample E.toEquiv f+sample E.toEquiv f).card:ℝ)-
      mean_total (Fintype.card X) (Fintype.card Y))^2)=
    ((Fintype.card X-1:ℕ):ℝ)*(diagonal_total (Fintype.card X) (Fintype.card Y)+
      ((Fintype.card X-2:ℕ):ℝ)*(Fintype.card Y:ℝ)^2*((proper_squares Y).card:ℝ)^(Fintype.card X/4))-
      (Fintype.card Y:ℝ)^Fintype.card X*(1+((Fintype.card X-1:ℕ):ℝ)*Fintype.card Y-
        mean_total (Fintype.card X) (Fintype.card Y))^2 := by
  have h := centered_sum (fun f : X→Y => ((sample E.toEquiv f+sample E.toEquiv f).card:ℝ)) loss
    (1+((Fintype.card X-1:ℕ):ℝ)*Fintype.card Y) (mean_total (Fintype.card X) (Fintype.card Y))
    (sum_capacity E) (by simpa only [Fintype.card_fun,Nat.cast_pow] using total_first E hq)
  simpa only [Fintype.card_fun,Nat.cast_pow,loss_second] using h

end Green51GraphDoubleCovariance

#print axioms Green51GraphDoubleCovariance.loss
#print axioms Green51GraphDoubleCovariance.sum_capacity
#print axioms Green51GraphDoubleCovariance.loss_second
#print axioms Green51GraphDoubleCovariance.centered_sum
#print axioms Green51GraphDoubleCovariance.graph_variance_sum
