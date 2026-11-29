import Green51MatchingBinomial
import Green51OneTwoMissing

/-! # Size enumeration for one missing sum -/

open scoped Pointwise

namespace Green51MatchingProfiles
open Finset Green51DirectionCounts
open scoped Pointwise
variable {W G : Type*} [AddCommGroup W] [Module F W] [AddCommGroup G] [Module F G]
    [DecidableEq W] [DecidableEq G] [Fintype W] [Fintype G]

omit [Fintype W] in
theorem graph_iff (B : Finset (W × F)) :
    graphLike B ↔ ((0,1):W × F) ∉ B+B := by
  constructor
  · intro good mem
    obtain ⟨⟨x,a⟩,hx,⟨y,b⟩,hy,p⟩ := mem_add.mp mem
    have same : x=y := add_right_cancel ((congrArg Prod.fst p).trans (ZModModule.add_self y).symm)
    subst y
    have ab := good x a b hx hy
    have bad : a+b=1 := congrArg Prod.snd p
    rw [ab,ZModModule.add_self] at bad
    exact zero_ne_one bad
  · intro miss x a b hx hy
    by_contra ne
    have eq : a+b=1 := (show ∀ a b : F, a≠b → a+b=1 by decide) a b ne
    exact miss (mem_add.mpr ⟨_,hx,_,hy,Prod.ext (ZModModule.add_self x) eq⟩)

omit [Module F G] [Fintype G] in
theorem map_sum_mem {H : Type*} [AddCommGroup H] [DecidableEq H] (e : G ≃+ H) (B : Finset G) (u : G) :
    e u ∈ e.toEquiv.finsetCongr B + e.toEquiv.finsetCongr B ↔ u∈B+B := by
  constructor
  · intro m
    obtain ⟨x,hx,y,hy,eq⟩ := mem_add.mp m
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact mem_add.mpr ⟨a,ha,b,hb,e.injective ((map_add e a b).trans eq)⟩
  · intro m
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp m
    exact mem_add.mpr ⟨e a,mem_map.mpr ⟨a,ha,rfl⟩,e b,mem_map.mpr ⟨b,hb,rfl⟩,(map_add e a b).symm⟩

theorem direction_chart (u : G) (hu : u≠0) :
    ∃ W : Submodule F G, ∃ e : G ≃+ W × F, e u=(0,1) := by
  classical
  let L := line u
  let V := LinearMap.range L
  obtain ⟨W,h⟩ := V.exists_isCompl
  let k := LinearEquiv.ofInjective L (line_inj hu)
  let c : (W × F) ≃ₗ[F] G := ((LinearEquiv.refl F W).prodCongr k).trans (W.prodEquivOfIsCompl V h.symm)
  refine ⟨W,c.symm.toAddEquiv,c.symm_apply_eq.mpr ?_⟩
  change u = ((0:W):G)+line u 1
  simp [line]

noncomputable def slice (u : G) (k : ℕ) : Finset (Finset G) := by
  classical exact univ.filter fun B => u∉B+B ∧ B.card=k

theorem matching_profile (u : G) (hu : u≠0) (k : ℕ) :
    (slice u k).card = (Fintype.card G / 2).choose k * 2^k := by
  classical
  obtain ⟨W,e,eu⟩ := direction_chart u hu
  have order := Fintype.card_congr e.toEquiv
  rw [Fintype.card_prod,show Fintype.card F=2 by decide] at order
  have half : Fintype.card G /2=Fintype.card W := by omega
  rw [half,←binomial_profile (W := W)]
  let f := e.toEquiv.finsetCongr
  have sees (B : Finset G) : f B ∈ profile W k ↔ B ∈ slice u k := by
    simp only [profile,slice,mem_filter,mem_univ,true_and,graph_iff,←eu,f,
      Equiv.finsetCongr_apply,Finset.card_map]
    exact and_congr_left' (not_congr (map_sum_mem e B u))
  have same : (slice u k).map f.toEmbedding=profile W k := by
    ext B
    obtain ⟨T,rfl⟩ := f.surjective B
    simp [sees]
  rw [←same,card_map]
end Green51MatchingProfiles

#print axioms Green51MatchingProfiles.graph_iff
#print axioms Green51MatchingProfiles.map_sum_mem
#print axioms Green51MatchingProfiles.direction_chart
#print axioms Green51MatchingProfiles.slice
#print axioms Green51MatchingProfiles.matching_profile
