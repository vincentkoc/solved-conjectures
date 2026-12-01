import Green51RealizedSparsePowerIndices

/-! # Dyadic Poisson parameters realized by concrete exponents and field degrees -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51PowerOrbitOptima Green51RandomFrobeniusShears
open Green51EvenRelationCovers
open scoped Classical Topology

namespace Green51SparseOrbitCounts

def criticalRows (i b : ℕ) : ℕ := 2*extensionDegree i-(i+3)+b

theorem rows_identity (i b : ℕ) :
    (2:ℝ)^criticalRows i b*2^(i+3)=((2:ℝ)^extensionDegree i)^2*2^b := by
  rw [←pow_add,←pow_mul,←pow_add]
  congr 1
  have := degree_lower i
  unfold criticalRows
  omega

theorem critical_ratios {q u v h R : ℝ} (qp : 0 < q) (up : 3 < u) (vp : 0 < v)
    (size : h*(u-3)=q-1) (rows : R*u=q^2*v) :
    h/q=((1-1/q)/(1-3*(1/u)))*(1/u) ∧
    q*h/R=((1-1/q)/(1-3*(1/u)))*(1/v) := by
  have up' : 0 < u := by linarith
  have gap : 0 < 1-3*(1/u) := by rw [mul_one_div,sub_pos,div_lt_one up'];exact up
  rw [(eq_div_iff (sub_pos.mpr up).ne').mpr size,(eq_div_iff up'.ne').mpr rows]
  constructor <;> field_simp [qp.ne',up'.ne',vp.ne',(sub_pos.mpr up).ne',gap.ne'] <;> ring

variable {K : ℕ → Type*} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    [∀ i,CharP (K i) 2] [∀ i, Algebra F (K i)]

theorem realized_parameters (b : ℕ) (dim : ∀ i,Fintype.card (K i)=2^extensionDegree i) :
    Tendsto (fun i => ((orbit (K i) (2^((i+3)+extensionDegree i)-3)).card:ℝ)/Fintype.card (K i))
      atTop (𝓝 0) ∧
    Tendsto (fun i => (Fintype.card (K i):ℝ)*(orbit (K i) (2^((i+3)+extensionDegree i)-3)).card/
      (2:ℝ)^criticalRows i b) atTop (𝓝 (rate b)) := by
  have ge : Tendsto (fun i : ℕ => i+3) atTop atTop :=
    tendsto_atTop_mono (fun i => (show i ≤ i+3 by omega)) tendsto_id
  have gm := tendsto_atTop_mono degree_lower ge
  have zm := rate_limit.comp gm
  have ze := rate_limit.comp ge
  let factor := fun i => (1-rate (extensionDegree i))/(1-3*rate (i+3))
  have near : Tendsto factor atTop (𝓝 1) := by
    have top := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))).sub zm
    have bot := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))).sub (ze.const_mul 3)
    convert top.div bot (by norm_num) using 1 <;> first | rfl | norm_num
  have both (i : ℕ) := by
    let h : ℝ := (orbit (K i) (2^((i+3)+extensionDegree i)-3)).card
    have size : h*(sparseIndex i:ℝ)=(2:ℝ)^extensionDegree i-1 := by
      have cast := congrArg (fun x : ℕ => (x:ℝ)) (realized_orbit i (dim i))
      simp only [Nat.cast_mul,Nat.cast_sub (Nat.one_le_two_pow (n:=extensionDegree i)),
        Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at cast
      exact cast
    have ix : (sparseIndex i:ℝ)+3=(2:ℝ)^(i+3) := by exact_mod_cast (index_size i).1
    have ip : 0 < (sparseIndex i:ℝ) := by exact_mod_cast (index_size i).2
    have gap : 3 < (2:ℝ)^(i+3) := by linarith
    have prod : h*((2:ℝ)^(i+3)-3)=(2:ℝ)^extensionDegree i-1 := by rwa [←ix,add_sub_cancel_right]
    exact critical_ratios (q:=(2:ℝ)^extensionDegree i) (by positivity) gap
      (show (0:ℝ) < 2^b by positivity) prod (rows_identity i b)
  constructor
  · have lim : Tendsto (fun i => factor i*rate (i+3)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero] using near.mul ze
    apply lim.congr' (Eventually.of_forall (fun i => ?_))
    rw [dim i,Nat.cast_pow,Nat.cast_ofNat]
    exact (both i).1.symm
  · have lim : Tendsto (fun i => factor i*rate b) atTop (𝓝 (rate b)) := by
      simpa only [one_mul] using near.mul_const (rate b)
    apply lim.congr' (Eventually.of_forall (fun i => ?_))
    rw [dim i,Nat.cast_pow,Nat.cast_ofNat]
    exact (both i).2.symm

theorem realized_cover (b : ℕ) (z : (i : ℕ) → Fin (criticalRows i b) → K i)
    (dim : ∀ i,Fintype.card (K i)=2^extensionDegree i) :
    Tendsto (fun i => ((allCovers (z i) (i+3)).card:ℝ)/
      Fintype.card (Fin (criticalRows i b) → (K i)ˣ×K i)) atTop (𝓝 (Real.exp (-(rate b)))) := by
  have ge : Tendsto (fun i : ℕ => i+3) atTop atTop :=
    tendsto_atTop_mono (fun i => (show i ≤ i+3 by omega)) tendsto_id
  obtain ⟨thin,scale⟩ := realized_parameters b dim
  apply original_cover_law extensionDegree (fun i => i+3) (fun i => criticalRows i b) z
    (tendsto_atTop_mono degree_lower ge) (fun i => by have := degree_lower i;omega) dim thin _ scale
  unfold rate
  positivity

theorem dyadic_field_cover (b : ℕ)
    (z : (i : ℕ) → Fin (criticalRows i b) → GaloisField 2 (extensionDegree i)) :
    letI : (i : ℕ) → Fintype (GaloisField 2 (extensionDegree i)) := fun _ => Fintype.ofFinite _
    Tendsto (fun i => ((allCovers (z i) (i+3)).card:ℝ)/
      Fintype.card (Fin (criticalRows i b) →
        (GaloisField 2 (extensionDegree i))ˣ×GaloisField 2 (extensionDegree i)))
      atTop (𝓝 (Real.exp (-(rate b)))) := by
  letI : (i : ℕ) → Fintype (GaloisField 2 (extensionDegree i)) := fun _ => Fintype.ofFinite _
  apply realized_cover b z
  intro i
  rw [←Nat.card_eq_fintype_card]
  exact GaloisField.card 2 _ (by have := degree_lower i;omega)

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.criticalRows
#print axioms Green51SparseOrbitCounts.rows_identity
#print axioms Green51SparseOrbitCounts.critical_ratios
#print axioms Green51SparseOrbitCounts.realized_parameters
#print axioms Green51SparseOrbitCounts.realized_cover
#print axioms Green51SparseOrbitCounts.dyadic_field_cover
