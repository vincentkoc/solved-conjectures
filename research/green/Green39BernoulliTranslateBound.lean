import Green39NewmanHittingBound

/-! # Newman's Bernoulli bound for a prescribed translate cover -/

open Finset Real Green39IndependentHitting Green39WeightedSubsetAverage Green39NewmanHittingBound
open scoped Pointwise

namespace Green39BernoulliTranslateBound

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

private def edge (T : Finset G) (y : G) := T.image fun t => y-t

omit [Fintype G] in
private theorem incident (x y : G) (T : Finset G) : x∈edge T y ↔ y∈T.image (fun t => x+t) := by
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨t,ht,sub_add_cancel ..⟩
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨t,ht,add_sub_cancel_right ..⟩

theorem covering (T : Finset G) (nonempty : T.Nonempty) {p q : ℝ} (pp : 0<p) (qp : 0<q) (norm : p+q=1) :
    avg p q univ (fun A : Finset G => mark (A+T=univ)) ≤ exp (-(Fintype.card G:ℝ)*q^T.card/T.card) := by
  have size (j : G) : (edge T j).card=T.card := card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h)
  have degree (x : G) : (univ.filter fun j => x∈edge T j).card=T.card := by
    have eq : (univ.filter fun j => x∈edge T j)=T.image (fun t => x+t) := by ext j;simp only [mem_filter,mem_univ,true_and,incident]
    rw [eq,card_image_of_injective _ (add_right_injective _)]
  have event (A : Finset G) : A+T=univ ↔ ∀ j, ¬Disjoint A (edge T j) := by
    constructor
    · intro cov j
      obtain ⟨a,ha,t,ht,eq⟩ := mem_add.mp (show j∈A+T by rw [cov];exact mem_univ _)
      exact not_disjoint_iff.mpr ⟨a,ha,(incident a j T).mpr (mem_image.mpr ⟨t,ht,eq⟩)⟩
    · intro all
      apply eq_univ_of_forall
      intro j
      obtain ⟨a,ha,ind⟩ := not_disjoint_iff.mp (all j)
      obtain ⟨t,ht,eq⟩ := mem_image.mp ((incident a j T).mp ind)
      exact mem_add.mpr ⟨a,ha,t,ht,eq⟩
  have base := hitting (edge T) size degree (card_pos.mpr nonempty) pp qp norm
  have hmean : avg p q univ (fun A : Finset G => mark (A+T=univ)) = avg p q univ (fun A => mark (∀ j, ¬Disjoint A (edge T j))) :=
    congrArg (avg p q univ) (funext fun A => congrArg mark (propext (event A)))
  rw [hmean]
  apply base.trans
  have qr : q≤1 := by linarith only [norm,pp]
  have powle := pow_le_one₀ qp.le qr (n:=T.card)
  have e : 1-q^T.card ≤ exp (-(q^T.card)) := by linarith only [add_one_le_exp (-(q^T.card))]
  have power := rpow_le_rpow (sub_nonneg.mpr powle) e (show 0≤(Fintype.card G:ℝ)/T.card by positivity)
  apply power.trans_eq
  rw [←exp_mul]
  congr 1
  ring

#print axioms covering

end Green39BernoulliTranslateBound
