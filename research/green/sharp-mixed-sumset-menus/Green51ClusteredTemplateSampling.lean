import Green51UniformMixedSampleError
import Green51DisjointSliceCost

/-! # A parent sample inherits an atypically small mixed sumset from a compressed part -/

open scoped Pointwise

open Finset Filter Topology Real Green51CrossSumProfiles
namespace Green51SharpMixedMenus
open scoped Classical Pointwise
variable {G : Type*} [AddGroup G] [DecidableEq G] [Fintype G]

noncomputable def too_large (D : Finset (Finset G)) (b : ℕ) (u : ℝ) :=
  (univ.powersetCard b).filter fun B => ∀ A∈D,u≤((B+A).card:ℝ)/Fintype.card G

theorem sum_union_count {B P : Finset G} (sub : P⊆B) (A : Finset G) :
    (B+A).card≤(P+A).card+((B\P)+A).card := by
  have eq : B=P∪(B\P) := by rw [union_comm,sdiff_union_of_subset sub]
  calc (B+A).card=((P+A)∪((B\P)+A)).card := congrArg card (by conv_lhs => rw [eq,union_add])
       _ ≤ _ := card_union_le ..

theorem clustered_fraction (D : Finset (Finset G)) {a b m : ℕ} {lam ε u κ : ℝ} (hl : 0≤lam)
    (live : a≤Fintype.card G) (room : b≤Fintype.card G) (small : m<b) (space : 2*m*(b-m)≤Fintype.card G)
    (shape : ∀ A∈D,A.card=a) (cluster : ∀ P : Finset G,P.card=m → ∃ A∈D,((P+A).card:ℝ)/Fintype.card G≤κ)
    (gap : κ+(1-exp (-lam))+2*ε≤u) :
    ((too_large D b u).card:ℝ)/((Fintype.card G).choose b:ℝ)≤
      2*((single_count (worst_template G a (b-m) lam ε) (b-m) lam ε:ℝ)/((Fintype.card G).choose (b-m):ℝ)) := by
  classical
  let E := (univ : Finset G)
  let N := Fintype.card G
  let t := b-m
  let δ := (single_count (worst_template G a t lam ε) t lam ε:ℝ)/(N.choose t:ℝ)
  let A (P : Finset G) := if h : P.card=m then Classical.choose (cluster P h) else ∅
  have chosen (P : Finset G) (h : P.card=m) : A P∈D ∧ ((P+A P).card:ℝ)/N≤κ := by
    simpa only [A,dif_pos h,N] using Classical.choose_spec (cluster P h)
  have denom : (0:ℝ)<N.choose t := by exact_mod_cast Nat.choose_pos ((Nat.sub_le b m).trans room)
  have aux := split_fraction E small (by simpa [E] using room) (by simpa [E] using space)
    (too_large D b u) (filter_subset ..) (fun P => mixed_failures {A P} t lam ε) (δ:=δ)
  apply (show ((too_large D b u).card:ℝ)/(E.card.choose b:ℝ)≤2*δ from aux ?_ (by dsimp [δ];positivity) ?_)
  · intro P hp B hb sub
    have pick := chosen P (mem_powersetCard.mp hp).2
    have h := (mem_filter.mp hb).2 (A P) pick.1
    have cnt := sum_union_count sub (A P)
    have frac : ((B+A P).card:ℝ)/N≤((P+A P).card:ℝ)/N+(((B\P)+A P).card:ℝ)/N := by
      rw [←add_div];apply div_le_div_of_nonneg_right _ (by positivity);exact_mod_cast cnt
    have err := abs_le.mp (sumset_error (B\P) (A P) hl)
    change u≤((B+A P).card:ℝ)/N at h
    have bad : ε≤ mixed_distance (B\P) (A P) lam := by
      dsimp only [N] at *
      linarith only [h,frac,pick.2,gap,err.2]
    have sizeB := (mem_powersetCard.mp (mem_filter.mp hb).1).2
    have sizeP := (mem_powersetCard.mp hp).2
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_sdiff_of_subset sub,sizeB,sizeP]⟩,
      A P,mem_singleton_self _,bad⟩
  · intro P hp
    have pick := chosen P (mem_powersetCard.mp hp).2
    have h := (worst_spec (G:=G) (t:=t) lam ε live).2 (A P) (shape _ pick.1)
    change (single_count (A P) t lam ε:ℝ)≤_*(N.choose t:ℝ)
    dsimp [δ];rw [div_mul_cancel₀ _ (ne_of_gt denom)]
    exact_mod_cast h

end Green51SharpMixedMenus

#print axioms Green51SharpMixedMenus.too_large
#print axioms Green51SharpMixedMenus.sum_union_count
#print axioms Green51SharpMixedMenus.clustered_fraction
