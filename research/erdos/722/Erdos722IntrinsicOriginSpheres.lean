import Erdos722TwoByThreePencilDistances

/-! The two spheres can be counted directly as sets of points, using only
the block incidence relation, the pole and the initial ordered pair. -/
namespace Erdos722.PencilDistances
open CompositumPencils OnePoint SublinePencils
open scoped Classical
variable {V W : Type*}

def shell (D : Finset (Finset V)) (t : V) (f : V × V) (n : ℕ) (z : V) : Prop :=
  arrival D t f n z ∧ ∀ i<n,¬arrival D t f i z

theorem shell_map (e : V ≃ W) {D : Finset (Finset V)} {C : Finset (Finset W)}
    (h : ∀ B,B∈D ↔ B.map e.toEmbedding∈C) (t : V) (f : V × V) (n : ℕ) (z : V) :
    shell D t f n z ↔ shell C (e t) (pairMap e f) n (e z) := by
  simp only [shell,←arrival_relabel e h]

theorem shell_card_map (e : V ≃ W) {D : Finset (Finset V)} {C : Finset (Finset W)}
    (h : ∀ B,B∈D ↔ B.map e.toEmbedding∈C) (t : V) (f : V × V) (n : ℕ) :
    Nat.card {z // shell D t f n z}=Nat.card {z // shell C (e t) (pairMap e f) n z} :=
  Nat.card_congr (e.subtypeEquiv (shell_map e h t f n))

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] (E F : Subfield K)
variable [Fintype E] [Fintype F]

omit [DecidableEq K] [Fintype K] [Fintype E] [Fintype F] in
theorem ProductSum.in_join {n : ℕ} {z : K} (h : ProductSum E F n z) : z∈E⊔F := by
  induction h with
  | nil => exact (E⊔F).zero_mem
  | add _ ha hb ih =>
    exact (E⊔F).add_mem ih ((E⊔F).mul_mem ((show E≤E⊔F from le_sup_left) ha) ((show F≤E⊔F from le_sup_right) hb))

theorem point_in_shell {n : ℕ} (positive : 0<n) {z : OnePoint K}
    (h : shell (design E∪design F) ∞ (finiteFrame (0:K) 1) n z) :
    ∃ d : localDirections E F,z=(↑(d.val:K) : OnePoint K) := by
  obtain ⟨g,hg,eq⟩ := h.1
  obtain ⟨y,v,a,w,_,rfl,ha,_,ey,_⟩ := lower_fit E F one_ne_zero hg
  have same : y=a := by simpa using ey
  have pt : (↑a : OnePoint K)=z := by simpa only [finiteFrame,same] using eq
  have nz : a≠0 := by
    rintro rfl
    exact h.2 0 positive ⟨finiteFrame (0:K) 1,.refl,pt⟩
  exact ⟨⟨Units.mk0 a nz,ha.in_join E F⟩,pt.symm⟩

theorem scalar_shell (n : ℕ) (d : localDirections E F) :
    exactCost E F 0 1 d n ↔ shell (design E∪design F) ∞ (finiteFrame (0:K) 1) n (↑(d.val:K)) := by
  simp only [exactCost,lands,shell,zero_add,OneMemClass.coe_one,Units.val_one]

theorem point_spheres (n : ℕ) (positive : 0<n) :
    Nat.card {d // exactCost E F 0 1 d n}=Nat.card {z // shell (design E∪design F) ∞ (finiteFrame (0:K) 1) n z} := by
  let f (d : {d // exactCost E F 0 1 d n}) : {z // shell (design E∪design F) ∞ (finiteFrame (0:K) 1) n z} :=
    ⟨↑(d.val.val:K),(scalar_shell E F n _).mp d.property⟩
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro a b eq
    exact Subtype.ext (Subtype.ext (Units.ext (OnePoint.coe_eq_coe.mp (congrArg Subtype.val eq))))
  · rintro ⟨z,hz⟩
    obtain ⟨d,rfl⟩ := point_in_shell E F positive hz
    exact ⟨⟨d,(scalar_shell E F n d).mpr hz⟩,rfl⟩

end Erdos722.PencilDistances

#print axioms Erdos722.PencilDistances.shell
#print axioms Erdos722.PencilDistances.shell_map
#print axioms Erdos722.PencilDistances.shell_card_map
#print axioms Erdos722.PencilDistances.ProductSum.in_join
#print axioms Erdos722.PencilDistances.point_in_shell
#print axioms Erdos722.PencilDistances.scalar_shell
#print axioms Erdos722.PencilDistances.point_spheres
