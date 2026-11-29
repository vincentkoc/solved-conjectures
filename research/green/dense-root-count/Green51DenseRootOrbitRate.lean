import Green51DenseLogBounds
import Green51RootCardTransport
import Green51TwoTermHyperplaneCount

/-! # Exponential rate of dense one-hole rows with more than one translation orbit of roots -/

open scoped Pointwise

namespace Green51ExceptionalRoots
open Green51OneHoleRoots Green51HyperplaneAsymptotic Filter Module
open scoped Classical Topology Pointwise

theorem lower_of_dimension {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    {n : ℕ} (dim : finrank (ZMod 2) V=n+3) (large : 8≤ n) :
    8^(2^n)≤2*(irregularRows V (4*2^n)).card := by
  let W := Fin n → ZMod 2
  have eqdim : finrank (ZMod 2) (W×Tri)=finrank (ZMod 2) V := by simp [W,Tri,dim,Module.finrank_prod]
  let e := (LinearEquiv.ofFinrankEq (W×Tri) V eqdim).toAddEquiv
  have cardW : Fintype.card W=2^n := by simp [W]
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 1≤ n by omega)
  have pow : 2^n=2*(2^t) := by rw [ht,pow_add]; simp
  have qt : 128≤2^t := Nat.pow_le_pow_right (by decide : 0<2) (show 7≤ t by omega)
  have lo := half_lower W qt (cardW.trans pow)
  rw [←pow] at lo
  have big : 1< Fintype.card (W×Tri) := by
    have positive := pow_pos (by decide : 0<(2:ℕ)) n
    norm_num [Tri,Fintype.card_prod,cardW]
    omega
  rwa [irregular_transport e (by positivity) big] at lo

noncomputable def dense_count (n : ℕ) := (irregularRows (Half n) (4*scale n)).card

theorem dense_count_rate :
    Tendsto (fun n => Real.log (dense_count n)/((8:ℝ)*scale n)) atTop (𝓝 (Real.log 8/8)) := by
  have grow : Tendsto (fun n => (8:ℝ)*scale n) atTop atTop := by
    apply Filter.Tendsto.const_mul_atTop (by norm_num)
    exact tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ)))
  apply log_rate scale dense_count grow
  filter_upwards [eventually_ge_atTop 8] with n hn
  have hp : 0< scale n := by unfold scale; positivity
  refine ⟨hp,lower_of_dimension (V:=Half n) (by simp [Half]) hn,?_⟩
  apply power_upper hp (half_size n)
  exact (show 4*scale n=2^(n+2) by simp [scale,pow_add,Nat.mul_comm])

end Green51ExceptionalRoots

#print axioms Green51ExceptionalRoots.lower_of_dimension
#print axioms Green51ExceptionalRoots.dense_count
#print axioms Green51ExceptionalRoots.dense_count_rate
