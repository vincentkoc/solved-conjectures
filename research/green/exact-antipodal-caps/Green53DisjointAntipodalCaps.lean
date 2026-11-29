import Green53AntipodalCapSumset
import Green53ExactCapVolumes

/-! # The missing differences form disjoint antipodal caps -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53ExactMedianCaps
open scoped Classical

noncomputable def omitted {K n : ℕ} (b : Fin K → Frame n) (c : Fin K → Cube n) (R : ℕ)
    (T : Finset (Cube n)) :=
  univ.filter fun y => y∉erased_uncovered b c R T+erased_uncovered b c R T

noncomputable def pull_cap {n : ℕ} (g : Frame n) (h : ℕ) :=
  (near_words n h).map g.symm.toEquiv.toEmbedding

theorem mem_pull_cap {n h : ℕ} (g : Frame n) (y : Cube n) :
    y∈pull_cap g h ↔ (zeros (g y)).card<h := by
  change y∈(near_words n h).map g.symm.toEquiv.toEmbedding ↔ _
  constructor
  · intro hy
    obtain ⟨v,hv,e⟩ := mem_map.mp hy
    change g.symm v=y at e
    rw [←e,g.apply_symm_apply]
    exact (mem_filter.mp hv).2
  · intro hy
    exact mem_map.mpr ⟨g y,mem_filter.mpr ⟨mem_univ _,hy⟩,g.symm_apply_apply y⟩

theorem disjoint_caps {K n R : ℕ} {b : Fin K → Frame n} (good : exact_caps b)
    (rad : R≤n/2+n/cap_scale K) (i j : Fin K) (ne : i≠j) :
    Disjoint (pull_cap (b i) (2*(R+1)-n)) (pull_cap (b j) (2*(R+1)-n)) := by
  rw [disjoint_left]
  intro y hi hj
  have a := (mem_pull_cap _ _).mp hi
  have b' := (mem_pull_cap _ _).mp hj
  exact ne ((good R rad (fun _ => 0) y).2.2 i j (by omega) (by omega))

theorem omitted_count {K n : ℕ} {b : Fin K → Frame n} (good : exact_caps b)
    (c : Fin K → Cube n) (R : ℕ) (rad : R≤n/2+n/cap_scale K) (T : Finset (Cube n))
    (small : 2*T.card<2^(n/4)) :
    (omitted b c R T).card=K*∑ j∈range (2*(R+1)-n),n.choose j := by
  classical
  let h := 2*(R+1)-n
  have eqn : omitted b c R T=univ.biUnion (fun i => pull_cap (b i) h) := by
    ext y
    simp only [omitted,mem_filter,mem_univ,true_and,mem_biUnion,mem_pull_cap,exact_sumset good c R rad T small]
    push_neg
    exact exists_congr fun i => by dsimp [h]; omega
  rw [eqn,card_biUnion]
  · simp [pull_cap,near_words_card,h]
  · intro i _ j _ ne
    exact disjoint_caps good rad i j ne

end Green53ExactMedianCaps

#print axioms Green53ExactMedianCaps.omitted
#print axioms Green53ExactMedianCaps.pull_cap
#print axioms Green53ExactMedianCaps.mem_pull_cap
#print axioms Green53ExactMedianCaps.disjoint_caps
#print axioms Green53ExactMedianCaps.omitted_count
