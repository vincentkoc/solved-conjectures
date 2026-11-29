import Green33PowerPatch

/-! # Lifting a multiple basis through every large square power -/

namespace Green33PowerSeedTransfer

open Finset Filter Green33PowerSlopes Green33MultiplicityGraphLift Green33PowerPatch

variable {H G : Type*} [AddCommGroup H] [DecidableEq H] [AddCommGroup G]
  [DecidableEq G] [Fintype G]

abbrev Power (G : Type*) (n : ℕ) := Fin n → G

/-- Repartition four coordinate blocks with the same combined length. -/
def regroup (G : Type*) [AddCommGroup G] {a b c e : ℕ} (h : a+b=c+e) :
    (Power G a × Power G b) ≃+ (Power G c × Power G e) :=
  (splitPower G a b).symm.trans
    ((AddEquiv.arrowCongr (finCongr h) (AddEquiv.refl G)).trans (splitPower G c e))

omit [AddCommGroup H] [DecidableEq G] [Fintype G] in
private lemma slopes_on (S : Finset H) {m : ℕ}
    (h : ∃ a : Fin S.card → Power G m →+ Power G m,
      ∀ i j, i ≠ j → Function.Bijective (a i - a j)) :
    ∃ f : H → Power G m →+ Power G m, ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      Function.Surjective (f a - f b) := by
  classical
  obtain ⟨a,ha⟩ := h
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  let f (x : H) := if hx : x ∈ S then a (e ⟨x,hx⟩) else 0
  refine ⟨f,?_⟩
  intro x hx y hy hxy
  simp only [f,dif_pos hx,dif_pos hy]
  apply (ha _ _ ?_).surjective
  exact fun h => hxy (congrArg Subtype.val (e.injective h))

/-- Each exceptional label costs `g |G|^(m-j)` points, in addition to one
common patch of size `|G|^(m+j)`.  The exceptional labels may be all the
doubles of seed elements for sums, or just zero for differences. -/
theorem eventually_lift (G : Type*) [AddCommGroup G] [DecidableEq G] [Fintype G]
    (hG : 1 < Fintype.card G) (d : Bool) {g : ℕ} (S E : Finset H) (hS : Basis d g S)
    (hE : ∀ a ∈ S, a+sign d a ∈ E) (j : ℕ) :
    ∀ᶠ m in atTop, ∃ B : Finset (H × Power G m × Power G m), Basis d g B ∧
      B.card ≤ S.card * Fintype.card G ^ m + Fintype.card G ^ (m+j) +
        E.card * (g * Fintype.card G ^ (m-j)) := by
  classical
  filter_upwards [eventually_bijective_differences G S.card, eventually_ge_atTop j,
    eventually_ge_atTop g] with m hm hj hg
  obtain ⟨f,hf⟩ := slopes_on S hm
  let U := Power G (m+j)
  let W := Power G (m-j)
  have hcard : g ≤ Fintype.card U := by
    simp only [U,Power,Fintype.card_fun,Fintype.card_fin]
    exact hg.trans ((by omega : m ≤ m+j).trans (Nat.le_of_lt (Nat.lt_pow_self hG)))
  obtain ⟨P,Q,hP,hQ,hPQ⟩ := rectangle (U := U) (W := W) d g hcard
  let e : (U × W) ≃+ (Power G m × Power G m) := regroup G (by omega)
  let P' := P.map e.toEquiv.toEmbedding
  let Q' := Q.map e.toEquiv.toEmbedding
  have hh (v : Power G m × Power G m) : g ≤ (pairs d P' Q' v).card := by
    obtain ⟨z,rfl⟩ := e.surjective v
    rw [show (pairs d P' Q' (e z)).card = _ from card_pairs_map d e P Q z]
    exact hPQ z
  obtain ⟨B,hB,hc⟩ := repaired_graphs d S E f hf hE hS P' Q' hh
  refine ⟨B,hB,?_⟩
  simpa only [P',Q',card_map,hP,hQ,U,W,Power,Fintype.card_fun,Fintype.card_fin] using hc

#print axioms Green33PowerSeedTransfer.regroup
#print axioms Green33PowerSeedTransfer.eventually_lift

end Green33PowerSeedTransfer
