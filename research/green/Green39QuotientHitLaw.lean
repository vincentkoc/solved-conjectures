import Green39DisjointHitLaw

/-! # Bernoulli translate coverage by one subgroup in a finite abelian group -/

open Finset Green39IndependentHitting Green39WeightedSubsetAverage Green39DisjointHitLaw
open scoped Classical Pointwise

namespace Green39QuotientHitLaw

variable {G Q : Type*} [Fintype G] [AddCommGroup G] [Fintype Q] [AddCommGroup Q]

noncomputable def fibre (φ : G →+ Q) (z : Q) : Finset G := univ.filter fun a => φ a=z

omit [Fintype Q] in
@[simp] theorem mem_fibre {φ : G →+ Q} {z : Q} {a : G} : a∈fibre φ z ↔ φ a=z := by simp [fibre]

omit [Fintype Q] in
theorem size (φ : G →+ Q) (surj : Function.Surjective φ) (z : Q) :
    (fibre φ z).card=(fibre φ 0).card := by
  obtain ⟨y,rfl⟩ := surj z
  have eq : fibre φ (φ y)=fibre φ 0+{y} := by
    ext a
    constructor
    · intro h
      exact Finset.mem_add.mpr ⟨a-y,mem_fibre.mpr (by rw [map_sub,mem_fibre.mp h,sub_self]),y,mem_singleton_self _,sub_add_cancel ..⟩
    · rintro h
      obtain ⟨x,hx,b,hb,rfl⟩ := Finset.mem_add.mp h
      simp [mem_singleton.mp hb,map_add,mem_fibre.mp hx]
  rw [eq,card_add_singleton]

theorem total (φ : G →+ Q) (surj : Function.Surjective φ) :
    Fintype.card G=Fintype.card Q*(fibre φ 0).card := by
  have eq := card_eq_sum_card_fiberwise (s:=(univ : Finset G)) (t:=(univ : Finset Q)) (f:=φ) (by simp)
  change (univ : Finset G).card=∑ z : Q,(fibre φ z).card at eq
  simpa [size φ surj] using eq

omit [Fintype Q] in
theorem event (φ : G →+ Q) (surj : Function.Surjective φ) (A : Finset G) :
    A+fibre φ 0=univ ↔ ∀ z : Q, ¬Disjoint A (fibre φ z) := by
  constructor
  · intro cov z
    obtain ⟨y,rfl⟩ := surj z
    obtain ⟨a,ha,t,ht,eq⟩ := Finset.mem_add.mp (show y∈A+fibre φ 0 by rw [cov];exact mem_univ _)
    exact not_disjoint_iff.mpr ⟨a,ha,mem_fibre.mpr (by rw [←eq,map_add,mem_fibre.mp ht,add_zero])⟩
  · intro hit
    apply eq_univ_of_forall
    intro y
    obtain ⟨a,ha,e⟩ := not_disjoint_iff.mp (hit (φ y))
    exact Finset.mem_add.mpr ⟨a,ha,y-a,mem_fibre.mpr (by rw [map_sub,mem_fibre.mp e,sub_self]),by abel⟩

theorem law (φ : G →+ Q) (surj : Function.Surjective φ) {p q : ℝ} (norm : p+q=1) :
    avg p q univ (fun A : Finset G => mark (A+fibre φ 0=univ))=(1-q^(fibre φ 0).card)^(Fintype.card Q) := by
  have apart : Pairwise fun i j => Disjoint (fibre φ i) (fibre φ j) := by
    intro i j diff
    exact disjoint_left.mpr fun _ h1 h2 => diff ((mem_fibre.mp h1).symm.trans (mem_fibre.mp h2))
  have result := uniform norm (fibre φ) apart univ (fun i _ => size φ surj i)
  simp only [mem_univ,true_implies,card_univ] at result
  simpa only [event φ surj] using result

theorem cyclic {b m : ℕ} [NeZero b] [NeZero (b*m)] (bp : 0<b) :
    ∃ T : Finset (ZMod (b*m)), T.card=m ∧ ∀ p q : ℝ, p+q=1 →
      avg p q univ (fun A : Finset (ZMod (b*m)) => mark (A+T=univ))=(1-q^m)^b := by
  let div : b∣b*m := dvd_mul_right b m
  let φ := (ZMod.castHom div (ZMod b)).toAddMonoidHom
  have surj : Function.Surjective φ := ZMod.castHom_surjective div
  have sizes := total φ surj
  simp only [ZMod.card] at sizes
  have sz : (fibre φ 0).card=m := Nat.eq_of_mul_eq_mul_left bp sizes.symm
  refine ⟨_,sz,fun p q norm => ?_⟩
  simpa only [sz,ZMod.card,eq_univ_iff_forall,Finset.mem_add] using law φ surj norm

#print axioms law
#print axioms cyclic

end Green39QuotientHitLaw
