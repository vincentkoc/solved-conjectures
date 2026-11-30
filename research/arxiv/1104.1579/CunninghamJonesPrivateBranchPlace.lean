import CunninghamJonesExtremalBranch
import CunninghamJonesAffinePlaces
import CunninghamJonesCriticalSpecialization

/-! At one branch, the chosen pencil has simple inertia and every larger dyadic scale splits. -/
namespace CunninghamChain.JonesJointFields
open Polynomial JonesMonodromy
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]

theorem regular_value_separable {p : K[X]} (hd : 0<p.natDegree) {b : K}
    (reg : ∀ y, p.eval y=b → p.derivative.eval y≠0) : (p-C b).Separable := by
  have deg : (p-C b).natDegree=p.natDegree := natDegree_sub_C
  have nz : p-C b≠0 := fun e => by rw [e,natDegree_zero] at deg;omega
  apply (nodup_roots_iff_of_splits nz (IsAlgClosed.splits _)).mp
  rw [Multiset.nodup_iff_count_le_one]
  intro y
  rw [count_roots]
  by_contra! many
  obtain ⟨v,d⟩ := (one_lt_rootMultiplicity_iff_isRoot nz).mp many
  apply reg y (sub_eq_zero.mp (by simpa [IsRoot] using v))
  simpa [IsRoot] using d

theorem private_branch_place [CharZero K] {p : K[X]} (hm : p.Monic) (hd : 1<p.natDegree)
    {b s : K} (ns : s≠0) (regular : (p-C b).Separable)
    (simple : ∀ x, p.derivative.eval x=0 → p.derivative.derivative.eval x≠0)
    (distinct : ∀ x y, p.derivative.eval x=0 → p.derivative.eval y=0 → p.eval x=p.eval y → x=y) :
    ∃ place : Algebra (RatFunc K) (seriesField K), letI := place
    let f := pencil p b s
    ¬(f.map (algebraMap (RatFunc K) (seriesField K))).Splits ∧
      (∃ U : Finset (seriesField K), f.natDegree≤U.card+2 ∧ ∀ x∈U, x∈f.rootSet (seriesField K)) ∧
      ∀ j : ℕ, 0<j → ((pencil p b ((4:K)^j*s)).map (algebraMap (RatFunc K) (seriesField K))).Splits := by
  obtain ⟨c,crit,away⟩ := extremal_critical hd regular
  let a := (p.eval c-b)/s
  let j := algebraMap (PowerSeries K) (seriesField K)
  let φ := affinePlace a s⁻¹ (inv_ne_zero ns)
  let : Algebra (RatFunc K) (seriesField K) := φ.toAlgebra
  refine ⟨φ.toAlgebra,?_⟩
  have pos : 0<p.natDegree := by omega
  have cent : b+s*a=p.eval c := by dsimp [a];field_simp;ring
  have eq : (pencil p b s).map φ=(localFibre p (p.eval c)).map j := by
    rw [show φ=affinePlace a s⁻¹ (inv_ne_zero ns) from rfl,pencil_at_place,cent,mul_inv_cancel₀ ns,
      ←rescale_local,PowerSeries.rescale_one,Polynomial.map_id]
  have deg : (pencil p b s).natDegree=p.natDegree := natDegree_sub_C.trans (hm.natDegree_map _)
  have pn : pencil p b s≠0 := fun e => by rw [e,natDegree_zero] at deg;omega
  obtain ⟨U,sz,roots⟩ := local_regular_roots hm pos (simple c crit)
    (fun x same dx => distinct x c dx crit same)
  refine ⟨?_,⟨U,deg ▸ sz,?_⟩,?_⟩
  · change ¬((pencil p b s).map φ).Splits
    rw [eq];exact localFibre_nonsplit hm pos crit
  · intro x hx
    rw [mem_rootSet_of_ne pn,←eval_map_algebraMap]
    change ((pencil p b s).map φ).eval x=0
    rw [eq];exact roots x hx
  · intro k hk
    let v := (4:K)^k
    change ((pencil p b (v*s)).map (affinePlace a s⁻¹ (inv_ne_zero ns))).Splits
    rw [pencil_at_place,←rescale_local]
    apply Splits.map
    apply Splits.map
    apply local_splits_of_regular hm pos
    apply regular_value_separable pos
    intro y hy dy
    apply away k hk y dy
    change p.eval y-b=v*(p.eval c-b)
    rw [hy]
    dsimp [a]
    field_simp
    ring

#print axioms regular_value_separable
#print axioms private_branch_place
end
end CunninghamChain.JonesJointFields
