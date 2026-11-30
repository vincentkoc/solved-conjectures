import Erdos722OverlapBarrierNormalization
import Erdos722PermutationTailCutoff
import Mathlib.Data.Nat.Choose.Bounds

/-! A prescribed dense partial design admits an adversarial partial packing
with uniformly near-mean overlap under every point relabelling. -/
namespace Erdos722.UnavoidableOverlap
open Finset Equiv Filter BlockRefinements CriticalOrbitPacking
open scoped Classical
noncomputable section

def overlapBarrier {v r k : ℕ} (D E : Finset (Finset (Fin v))) (c ε : ℝ) : Prop :=
  packing r k E ∧ c*(v:ℝ)^r≤E.card ∧ ∀ g : Perm (Fin v),
    c*(v:ℝ)^(2*r-k)≤((E∩transport g.toEmbedding D).card:ℝ) ∧
    |((E∩transport g.toEmbedding D).card:ℝ)-meanIntersection v k D.card E.card|≤
      ε*meanIntersection v k D.card E.card

theorem subcritical_packing_converse {r k : ℕ} (rk : r≤k) (range : k+2≤2*r)
    {α ε : ℝ} (ha : 0<α) (he : 0<ε) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ v : ℕ in atTop,∀ D : Finset (Finset (Fin v)),packing r k D →
      α*(v:ℝ)^r≤D.card → ∃ E,overlapBarrier (r:=r) (k:=k) D E c ε := by
  let δ := min (1/12:ℝ) (ε/12)
  have pd : 0<δ := lt_min (by norm_num) (by positivity)
  have d1 : δ≤1/12 := min_le_left ..
  have d2 : δ≤ε/12 := min_le_right ..
  let C : ℝ := k.choose r
  have c1 : 1≤C := by dsimp [C];exact_mod_cast Nat.choose_pos rk
  let γ := δ*α/(2*C)
  have pg : 0<γ := by dsimp [γ]; positivity
  have fg : γ*(2*C)=δ*α := by dsimp [γ]; field_simp
  let β := γ*α
  have pb : 0<β := mul_pos pg ha
  refine ⟨min γ β/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 1,
    factorial_tail_cutoff (mul_pos (sq_pos_of_pos pd) pb)] with v fit nz room
  intro D p dense
  let M : ℝ := v.choose k
  have pm : 0<M := by dsimp [M];exact_mod_cast Nat.choose_pos fit
  have pv : 0<(v:ℝ) := by exact_mod_cast nz
  have v1 : (1:ℝ)≤v := by exact_mod_cast nz
  have dp : 0<D.card := by
    exact_mod_cast lt_of_lt_of_le (mul_pos ha (pow_pos pv r)) dense
  have subset : D⊆(univ:Finset (Fin v)).powersetCard k :=
    fun A h => mem_powersetCard.mpr ⟨subset_univ _,p.1 A h⟩
  have dm : (D.card:ℝ)≤M := by
    dsimp [M]
    exact_mod_cast (show D.card≤v.choose k by simpa using card_le_card subset)
  let q := γ*(v:ℝ)^r/M
  have fq : q*M=γ*(v:ℝ)^r := by dsimp [q];field_simp
  have pq : 0<q := by dsimp [q];positivity
  have ga : γ≤α := by
    change δ*α/(2*C)≤α
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left c1 ha.le,mul_le_mul_of_nonneg_right d1 ha.le]
  have q1 : q≤1 := (div_le_one pm).mpr
    ((mul_le_mul_of_nonneg_right ga (pow_nonneg pv.le _)).trans (dense.trans dm))
  have small : q*M*C≤δ*D.card/2 := by
    rw [fq]
    nlinarith [mul_le_mul_of_nonneg_left dense pd.le,congrArg (fun x:ℝ => x*(v:ℝ)^r) fg]
  have vpow : (v:ℝ)^(2*r-k)*(v:ℝ)^k=(v:ℝ)^r*(v:ℝ)^r := by
    rw [←pow_add,←pow_add]
    congr 1
    omega
  have mk : M≤(v:ℝ)^k := by dsimp [M];exact_mod_cast Nat.choose_le_pow v k
  have lower : β*(v:ℝ)^(2*r-k)≤q*D.card := by
    apply (mul_le_mul_iff_left₀ pm).mp
    calc
      β*(v:ℝ)^(2*r-k)*M ≤ β*(v:ℝ)^(2*r-k)*(v:ℝ)^k := by gcongr
      _ = (γ*(v:ℝ)^r)*(α*(v:ℝ)^r) := by dsimp [β];linear_combination γ*α*vpow
      _ ≤ (γ*(v:ℝ)^r)*D.card := by gcongr
      _ = q*D.card*M := by rw [←fq];ring
  have grows : (v:ℝ)^2≤(v:ℝ)^(2*r-k) :=
    pow_le_pow_right₀ v1 (by omega)
  have rate : -(δ^2)*(q*D.card)≤-(δ^2*β)*(v:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left grows pb.le).trans lower) (sq_nonneg δ)]
  have room' : 2*(v.factorial:ℝ)*Real.exp (-(δ^2)*(q*D.card))<1/2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr rate) (by positivity)) room
  obtain ⟨E,ep,b⟩ := prescribed_finite_barrier p pq.le q1 pd (by linarith) dp
    (by simpa [M,C] using small) (by simpa using room')
  obtain ⟨es,all⟩ := normalized_barrier ep p (by simpa using Nat.choose_pos fit) dp pq.le pd.le (by linarith) b
  simp only [Fintype.card_fin] at es all
  refine ⟨E,ep,?_,?_⟩
  · change q*M/2≤(E.card:ℝ) at es
    rw [fq] at es
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left γ β) (pow_nonneg pv.le r)]
  · intro g
    obtain ⟨bot,dev⟩ := all g
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right (min_le_right γ β) (pow_nonneg pv.le (2*r-k))]
    · exact dev.trans (mul_le_mul_of_nonneg_right (by linarith) (by unfold meanIntersection;positivity))
#print axioms overlapBarrier
#print axioms subcritical_packing_converse
end
end Erdos722.UnavoidableOverlap
