import Green33FiniteCliqueMenu
import Green33ProgressionCharts

/-! A fixed number of generator choices and unrelated partitions still leave a
uniform gap in the number of cyclic residues explained by near-interval pairs. -/
open Finset
open scoped Classical
namespace Green33IntervalMenus
variable {N : ℕ} [NeZero N] {r : ℕ} {C : Fin r → Type*} [∀ i, DecidableEq (C i)]

def menuBudget (r : ℕ) := max 3 ((r+1)^(6257*r))

noncomputable def menuOutputs (A : Finset (ZMod N)) (e : Fin r → ZMod N ≃+ ZMod N)
    (f : (i : Fin r) → ZMod N → C i) : Finset (ZMod N) :=
  univ.biUnion (fun i => chartOutputs A (e i) (f i))

theorem direction_menu_gap (A : Finset (ZMod N)) (e : Fin r → ZMod N ≃+ ZMod N)
    (f : (i : Fin r) → ZMod N → C i) :
    2*menuBudget r*(menuOutputs A e f).card ≤ (menuBudget r-1)*A.card^2 := by
  classical
  let G (i : Fin r) := chartGraph A (e i) (f i)
  let W := ⨆ i, G i
  let D := menuBudget r
  let H := (menuOutputs A e f).card
  change 2*D*H ≤ (D-1)*A.card^2
  have big : 3≤D := Nat.le_max_left ..
  by_cases critical : A.card^2≤3*N
  · have free : W.CliqueFree (D+1) := by
      intro T clique
      have connected : cliqueMenu G T := by
        intro x hx y hy ne
        exact SimpleGraph.iSup_adj.mp (clique.isClique hx hy ne)
      have bounded : cliqueCaps G T (fun _ => 6257) := by
        intro i U _ cls
        exact chart_clique_bound A (e i) (f i) critical U cls
      have limit := finite_menu_ramsey G (6257*r) T _ (by simp [mul_comm]) connected bounded
      have large : (r+1)^(6257*r)≤D := Nat.le_max_right ..
      have eq := clique.card_eq
      omega
    let addPair : Sym2 A → ZMod N := Sym2.lift ⟨fun x y : A => x.val+y.val,fun _ _ => add_comm ..⟩
    have edges : H≤W.edgeFinset.card := by
      apply card_le_card_of_surjOn addPair
      intro v hv
      obtain ⟨i,_,m⟩ := mem_biUnion.mp hv
      obtain ⟨x,y,h,s⟩ := represent_chart_output A (e i) (f i) m
      refine ⟨Sym2.mk x y,SimpleGraph.mem_edgeFinset.mpr ?_,s⟩
      exact SimpleGraph.iSup_adj.mpr ⟨i,h⟩
    have maximum : W.edgeFinset.card≤(SimpleGraph.turanGraph A.card D).edgeFinset.card := by
      rw [SimpleGraph.card_edgeFinset_turanGraph]
      simpa only [Fintype.card_coe] using free.card_edgeFinset_le
    exact (Nat.mul_le_mul_left (2*D) (edges.trans maximum)).trans SimpleGraph.mul_card_edgeFinset_turanGraph_le
  · have bound : H≤N := by simpa only [ZMod.card] using card_le_univ (menuOutputs A e f)
    calc
      2*D*H ≤ 3*(D-1)*H := Nat.mul_le_mul_right H (by omega)
      _ = (D-1)*(3*H) := by ring
      _ ≤ (D-1)*A.card^2 := Nat.mul_le_mul_left _ (by omega)

#print axioms direction_menu_gap
end Green33IntervalMenus
