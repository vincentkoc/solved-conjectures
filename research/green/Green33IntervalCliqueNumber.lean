import Green33LocalIntervalPalette
import Green33SeparatedIntervalTriangle

/-! A clique has at most one part much larger than its smallest part. -/
open Finset
namespace Green33GeometricCells
open Green33IntervalBlocks
variable {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]

set_option maxRecDepth 8192 in
theorem interval_clique_bound (A : Finset (ZMod N)) (f : ZMod N → ι) (crit : A.card^2≤3*N)
    (T : Finset A) (edges : ∀ x ∈ T, ∀ y ∈ T, x≠y → anyInterval A f (f x) (f y)) :
    T.card≤6257 := by
  classical
  rcases T.eq_empty_or_nonempty with rfl|non
  · simp
  let w (x : A) := (arm A f (f x)).card
  obtain ⟨p,hp,least⟩ := T.exists_min_image w non
  let s := w p
  have positive : 0<s := card_pos.mpr ⟨p.val,mem_filter.mpr ⟨p.property,rfl⟩⟩
  have unique {x y : A} (hx : x∈T) (hy : y∈T) (ne : x≠y) : f x.val ≠ f y.val := by
    intro eq
    obtain ⟨L,h⟩ := edges x hx y hy ne
    rw [eq] at h
    exact distinct_arms _ h
  have big {x y : A} (hx : x∈T) (hy : y∈T) (tx : 4*s≤w x) (ty : 4*s≤w y) : x=y := by
    by_contra ne
    have px : p ≠ x := by
      intro eq
      subst x
      have h : 4*s ≤ s := tx
      omega
    have py : p ≠ y := by
      intro eq
      subst y
      have h : 4*s ≤ s := ty
      omega
    obtain ⟨L,xy⟩ := edges p hp x hx px
    obtain ⟨J,xz⟩ := edges p hp y hy py
    obtain ⟨K,yz⟩ := edges x hx y hy ne
    exact separated_triangle xy xz tx ty yz
  obtain ⟨localColor,sep⟩ := local_code_separates A f crit
  let S := largeParts A f
  let κ := Sum LocalIntervalCode (Option S)
  let code (x : A) : κ := if 4*s≤w x then Sum.inr none else
    if h : f x.val∈S then Sum.inr (some ⟨f x.val,h⟩) else Sum.inl (localColor (f x.val))
  have inject : Set.InjOn code (↑T) := by
    intro x hx y hy eq
    by_contra ne
    have nx := unique hx hy ne
    have hxy := edges x hx y hy ne
    by_cases bx : 4*s≤w x <;> by_cases by_ : 4*s≤w y
    · exact ne (big hx hy bx by_)
    · by_cases ly : f y.val∈S
      · simp only [code,if_pos bx,if_neg by_,dif_pos ly] at eq
        cases eq
      · simp [code,bx,by_,ly] at eq
    · by_cases lx : f x.val∈S
      · simp only [code,if_neg bx,if_pos by_,dif_pos lx] at eq
        cases eq
      · simp [code,bx,by_,lx] at eq
    · by_cases lx : f x.val∈S <;> by_cases ly : f y.val∈S
      · simp only [code,if_neg bx,if_neg by_,dif_pos lx,dif_pos ly] at eq
        exact nx (congrArg Subtype.val (Option.some.inj (Sum.inr.inj eq)))
      · simp [code,bx,by_,lx,ly] at eq
      · simp [code,bx,by_,lx,ly] at eq
      · have gap := sep _ _ lx ly ⟨s,positive,least x hx,Nat.lt_of_not_ge bx,
          least y hy,Nat.lt_of_not_ge by_⟩ hxy
        simp only [code,if_neg bx,if_neg by_,dif_neg lx,dif_neg ly] at eq
        exact gap (Sum.inl.inj eq)
  have inj : Function.Injective (fun u : T => code u.val) :=
    fun x y h => Subtype.ext (inject x.property y.property h)
  have bd : T.card ≤ Fintype.card κ := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ inj
  have count := large_count A f
  simp [κ,S,LocalIntervalCode,Fintype.card_fin] at bd
  omega

#print axioms interval_clique_bound
end Green33GeometricCells
