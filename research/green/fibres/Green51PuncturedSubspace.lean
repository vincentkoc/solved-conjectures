import Green51CubeRootSize
import Green51BalancedDimension
import Green51DerivativePairs

/-! # A punctured subspace obstructs sums one dimension below the threshold -/

namespace Green51FibreGraphs
open Finset
open scoped Classical Pointwise
variable {W G : Type*} [AddCommGroup W] [Module F W] [AddCommGroup G] [Module F G] [Fintype W] [Fintype G] [DecidableEq W] [DecidableEq G]
theorem partial_graph {A : Finset (W×G)} (exact0 : Exact ({0}:Finset G) A) :
    ∃ f : W → G, (∀ w v, (w, v) ∈ A → f w = v) ∧ ∀ h : W, h ≠ 0 → ∀ v : G, ∃ x : W, f x+f (x+h) = v := by
  classical
  have single (w : W) {a b : G} (ha : (w, a) ∈ A) (hb : (w, b) ∈ A) : a = b := by
    have hit : (0, a+b) ∈ A+A := mem_add.mpr ⟨(w, a), ha, (w, b), hb, Prod.ext (ZModModule.add_self w) rfl⟩
    have eq : a+b = 0 := by simpa using (exact0 _ _).mp hit
    exact add_right_cancel (eq.trans (ZModModule.add_self b).symm)
  let f (w : W) : G := if e : ∃ v, (w, v) ∈ A then e.choose else 0
  have agree (w : W) (v : G) (mem : (w, v) ∈ A) : f w = v := by
    have ne : ∃ z, (w, z) ∈ A := ⟨v, mem⟩
    dsimp only [f]; rw [dif_pos ne]; exact single w ne.choose_spec mem
  refine ⟨f, agree, ?_⟩
  intro h nh v
  obtain ⟨⟨x, b⟩, hx, ⟨y, c⟩, hy, e⟩ := mem_add.mp ((exact0 h v).mpr (Or.inl nh))
  have ex : x+y = h := congrArg Prod.fst e
  have ey : x+h = y := by rw [← ex, ← add_assoc, ZModModule.add_self, zero_add]
  exact ⟨x, by rw [ey, agree _ _ hx, agree _ _ hy]; exact congrArg Prod.snd e⟩

theorem smaller_impossible (m : ℕ) (hm : 2 ≤ m) (A : Finset (Cube (m+1)×Cube m)) :
    ¬Exact ({0}:Finset (Cube m)) A := by
  classical
  intro exact0
  obtain ⟨f, _, onto⟩ := partial_graph exact0
  let W := Cube (m+1)
  let G := Cube m
  letI : Finite (Module.Dual F (Cube m)) := Finite.of_injective
    (fun l : Module.Dual F (Cube m) => (l : Cube m → F)) (fun _ _ e => LinearMap.ext (congrFun e))
  letI : Fintype (Module.Dual F (Cube m)) := Fintype.ofFinite _
  have card (j : ℕ) : Fintype.card (Cube j) = 2^j := by simp [Cube, Fintype.card_fun, F]
  have tight : Fintype.card W = 2*Fintype.card G := by simp only [W, G, card, pow_succ, mul_comm]
  have dc : Fintype.card (Module.Dual F G) = 2^m := by
    rw [Module.card_eq_pow_finrank (K := F), Subspace.dual_finrank_eq]
    simp [F, G, Cube]
  have multi : 2^m ∣ Fintype.card W := by rw [tight, show Fintype.card G = 2^m from card m]; exact dvd_mul_left _ _
  have le := Green51FibreBalance.dimension_bound m (by omega) dc multi f 2 (fun h nh =>
    Green51FibreBalance.paired_derivative f h nh (onto h nh) tight)
  rw [show Fintype.card W = 2^(m+1) from card _] at le
  have lt : 2^(m+1)<2^(2*m) := Nat.pow_lt_pow_right (show 1<2 by decide) (by omega)
  omega
end Green51FibreGraphs

#print axioms Green51FibreGraphs.partial_graph
#print axioms Green51FibreGraphs.smaller_impossible
