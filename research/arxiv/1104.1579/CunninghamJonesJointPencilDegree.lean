import CunninghamJonesPrivateBranchPlace
import CunninghamJonesPencilGroup
import CunninghamJonesPrivateInertia

/-! The splitting fields of any finite set of distinct dyadic translates have independent geometric actions. -/
namespace CunninghamChain.JonesJointFields
open Polynomial JonesMonodromy
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

omit [IsAlgClosed K] in
theorem splitting_rank_eq_card (f : K[X]) : Module.finrank K f.SplittingField=Nat.card f.Gal := by
  let : IsGalois K f.SplittingField := {}
  exact (IsGalois.card_aut_eq_finrank K f.SplittingField).symm

def pencils (p : K[X]) (b s : K) (A : Finset ℕ) : (RatFunc K)[X] :=
  ∏ j∈A,pencil p b ((4:K)^j*s)

theorem joint_pencil_degree {n : ℕ} (hn : 1<n) {b s : K} (ns : s≠0)
    (regular : (geom K n-C b).Separable) (A : Finset ℕ) :
    Module.finrank (RatFunc K) (pencils (geom K n) b s A).SplittingField=n.factorial^A.card := by
  let p := geom K n
  have hn0 : (n:K)≠0 := by exact_mod_cast (show n≠0 by omega)
  have hn1 : (n:K)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
  have shape := geom_shape (K:=K) n
  have scales (k : ℕ) : (4:K)^k*s≠0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) ns
  induction A using Finset.induction_on_min with
  | empty =>
    rw [pencils,Finset.prod_empty,Finset.card_empty,pow_zero,splitting_rank_eq_card]
    exact Nat.card_unique
  | insert k A least ih =>
    have fresh : k∉A := fun h => (least _ h).false
    let u := (4:K)^k*s
    let q := pencils p b s A
    let f := pencil p b u
    obtain ⟨place,ram,⟨S,sz,roots⟩,unram⟩ := private_branch_place (p:=p) shape.1 (by rw [shape.2];exact hn)
      (scales k) regular (fun _ => simple_critical hn0 hn1) (fun _ _ => critical_values_injective hn0 hn1)
    let : Algebra (RatFunc K) (seriesField K) := place
    have sp : (q.map (algebraMap (RatFunc K) (seriesField K))).Splits := by
      unfold q pencils
      rw [Polynomial.map_prod]
      apply Splits.prod
      intro i hi
      have lt := least i hi
      have sc : (4:K)^i*s=4^(i-k)*u := by
        rw [show u=(4:K)^k*s from rfl,←mul_assoc,←pow_add,Nat.sub_add_cancel lt.le]
      rw [sc]
      exact unram _ (by omega)
    obtain ⟨fm,fs,_⟩ := geom_pencil_shape hn (b:=b) (scales k)
    have qm : q.Monic := monic_prod_of_monic _ _ (fun i _ => (geom_pencil_shape hn (b:=b) (scales i)).1)
    have bij := disjoint_from_split_factor (p:=f) (q:=q) fs fm.ne_zero qm.ne_zero
      (geom_pencil_symmetric hn (scales k) regular).2 ram sp S roots sz
    rw [pencils,Finset.prod_insert fresh,Finset.card_insert_of_notMem fresh,pow_succ]
    change Module.finrank (RatFunc K) (f*q).SplittingField=_
    rw [splitting_rank_eq_card,Nat.card_congr (Equiv.ofBijective _ bij),Nat.card_prod,
      ←splitting_rank_eq_card f,←splitting_rank_eq_card q,geom_pencil_rank hn (scales k) regular,ih,mul_comm]

#print axioms joint_pencil_degree
end
end CunninghamChain.JonesJointFields
