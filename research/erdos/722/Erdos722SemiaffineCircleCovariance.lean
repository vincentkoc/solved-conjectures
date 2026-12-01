import Erdos722NineTestPencilCompletion

/-! A scalar-square normal form intertwines every source homothety and
translation with one target homothety and translation, including when
the target has larger scalar dimension. -/
namespace Erdos722.OffPencil
open OnePoint SublinePencils SublineEmbeddings TransversalGrids
variable {K L : Type*} [Field K] [Field L]
variable (E : Subfield K) (F : Subfield L)

theorem chart_covariance (o v w : K) (O V W : L) (basis : Function.Surjective (point E o v w))
    (f : K → L) (σ : E ≃+* F)
    (rep : ∀ i j : E,f (point E o v w (i,j))=point F O V W (σ i,σ j))
    (a : E) (b : K) : ∃ d : L,∀ x : K,f ((a:K)*x+b)=(σ a:L)*f x+d := by
  obtain ⟨⟨c,h⟩,base⟩ := basis ((a:K)*o+b)
  refine ⟨point F O V W (σ c,σ h)-(σ a:L)*O,?_⟩
  intro x
  obtain ⟨⟨i,j⟩,rfl⟩ := basis x
  have eq : (a:K)*point E o v w (i,j)+b=point E o v w (c+a*i,h+a*j) := by
    dsimp only [point] at base ⊢
    push_cast
    linear_combination -base
  rw [eq,rep,rep]
  simp only [point,map_add,map_mul,Subfield.coe_add,Subfield.coe_mul]
  ring

variable [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable [CharP K 2] [CharP L 2] [Fintype E] [Fintype F]

omit [DecidableEq K] [Fintype K] in
theorem four_grid_covariance (order : Fintype.card E=4) (o v w : K)
    (basis : Function.Bijective (point E o v w)) (u : OnePoint K ↪ OnePoint L) (f : K ↪ L)
    (hi : u ∞=∞) (hf : ∀ x : K,u (↑x)=↑(f x)) (pass : gridPass E F o v w u) :
    ∃ σ : E ≃+* F,∀ (a : E) (b : K),∃ d : L,∀ x : K,f ((a:K)*x+b)=(σ a:L)*f x+d := by
  let g (i j : E) := f (point E o v w (i,j))
  have inj : Function.Injective (fun z : E×E ↦ g z.1 z.2) := f.injective.comp basis.1
  have grid := accepted_grid_lines E F o v w basis.1 u f hi hf pass
  obtain ⟨c,c0,c1⟩ := third_of_card (V:=E) (by omega : 2<Fintype.card E) 0 1
  obtain ⟨_,e,e0,e1,rep⟩ := grid_normal_form F g grid inj c c0 c1
  obtain ⟨σ,hσ⟩ := four_scalar_isomorphism ((Fintype.card_congr e).symm.trans order) e e0 e1
  refine ⟨σ,chart_covariance E F o v w (g 0 0) (g 1 0-g 0 0) (g 0 1-g 0 0) basis.2 f σ ?_⟩
  intro i j
  simpa only [hσ] using rep i j

end Erdos722.OffPencil

#print axioms Erdos722.OffPencil.chart_covariance
#print axioms Erdos722.OffPencil.four_grid_covariance
