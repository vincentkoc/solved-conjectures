import Green51FiniteTileExpansion
import Green51MissingDirectionProduct
import Mathlib.FieldTheory.Finiteness

/-! # Uniform reduction to at most two to the number of directions many vertices -/

open scoped Pointwise

namespace Green51PoissonRows
open Green51DirectionCounts Finset Module
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]

def tileConstant (r : ℕ) : ℕ := 2^(2^r) + r*(2^r)^2

theorem bounded_tile (S : Finset V) (nz : 0∉S) (non : S.Nonempty)
    {p : ℝ} (lo : 0≤p) (hi : p<1) :
    ∃ u w : ℕ, 0<u ∧ u≤2^S.card ∧ Fintype.card V=w*u ∧
    ∃ z : ℝ, 0≤z ∧ z≤1 ∧ survival S p=z^w ∧
      |(1-z)-(S.card:ℝ)*(u:ℝ)*p^2/2| ≤ (tileConstant S.card : ℝ)*p^3 := by
  classical
  let U := Submodule.span F (S : Set V)
  let T : Finset U := univ.filter fun x : U => x.val∈S
  have img : T.image U.subtype=S := by
    ext v
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hu).2
    · intro h
      exact mem_image.mpr ⟨⟨v,Submodule.subset_span h⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have tcard : T.card=S.card := (card_image_of_injective T U.subtype_injective).symm.trans (congrArg Finset.card img)
  have tc : (0:U)∉T := fun h => nz (mem_filter.mp h).2
  have nonU : Nontrivial U := by
    obtain ⟨v,hv⟩ := non
    let u : U := ⟨v,Submodule.subset_span hv⟩
    exact ⟨⟨u,0,fun eq => nz ((show v=0 from congrArg Subtype.val eq) ▸ hv)⟩⟩
  let r := finrank F U
  have pow : Fintype.card U=2^r := by simpa [F,r] using (Module.card_eq_pow_finrank (K:=F) (V:=U))
  have pos : 1<Fintype.card U := Fintype.one_lt_card_iff_nontrivial.mpr nonU
  have rank_le : r≤S.card := finrank_span_finset_le_card S
  have cap : Fintype.card U≤2^S.card := pow ▸ Nat.pow_le_pow_right (by decide) rank_le
  have rp : 0<r := by
    by_contra! le
    simp [pow,show r=0 by omega] at pos
  let m := 2^(r-1)
  have order : Fintype.card U=2*m := by
    rw [pow,show 2*m=2^(r-1)*2 by dsimp [m]; ring,←pow_succ]
    congr 1
    omega
  obtain ⟨w,c,f⟩ := embedded_survival U.subtype U.subtype_injective T hi
  refine ⟨Fintype.card U,w,by omega,cap,c,survival T p,survival_nonneg T lo hi.le,
    survival_le_one T lo hi.le,img ▸ f,?_⟩
  have h := tile_error T tc m order lo hi.le
  have half : (Fintype.card U:ℝ) = 2*(m:ℝ) := by exact_mod_cast order
  have main : ((T.card*m:ℕ):ℝ)*p^2=(S.card:ℝ)*(Fintype.card U:ℝ)*p^2/2 := by
    rw [half,tcard]; push_cast; ring
  rw [main] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg lo _)
  have mcap : m≤2^S.card := by omega
  have natcap : 2^(Fintype.card U)+(T.card*m)*Fintype.card U ≤ tileConstant S.card := by
    dsimp [tileConstant]
    apply Nat.add_le_add (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) cap)
    rw [tcard,pow_two,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul mcap cap)
  exact_mod_cast natcap

end Green51PoissonRows

#print axioms Green51PoissonRows.tileConstant
#print axioms Green51PoissonRows.bounded_tile
