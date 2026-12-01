import SplitDominationAllocations
import SplitDominationCapacity

/-! Realization of every order between the degree bound and the split capacity. -/

set_option pp.fullNames true

namespace Arxiv.«2107.00295».SplitSpectrum

open Finset SimpleGraph

theorem balanced_capacity (d : ℕ) :
    capacity d = (d/2+1)*((d+1)/2+1) := by
  let q := d/2
  rcases (show d=2*q ∨ d=2*q+1 by dsimp [q]; omega) with he|he
  · have h : (d+1)/2=q := by omega
    change (d+2)^2/4=(q+1)*((d+1)/2+1)
    rw [h,he,show (2*q+2)^2=((q+1)*(q+1))*4 by ring,Nat.mul_div_cancel _ (by decide : 0<4)]
  · have h : (d+1)/2=q+1 := by omega
    change (d+2)^2/4=(q+1)*((d+1)/2+1)
    rw [h,he,show (2*q+1+2)^2=1+((q+1)*(q+1+1))*4 by ring]
    omega

def Occurs (d n i : ℕ) : Prop := ∃ (G : SimpleGraph (Fin n)) (dec : DecidableRel G.Adj),
  letI := dec
  ∃ C : Finset (Fin n),Partition G C ∧ 0 < G.minDegree ∧ G.maxDegree=d ∧ G.indepDominationNumber=i

theorem comap_partition {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph W} {C : Finset W} (h : Partition G C) (e : V ≃ W) :
    Partition (G.comap e) (C.map e.symm.toEmbedding) := by
  have hm (v : V) : v ∈ C.map e.symm.toEmbedding ↔ e v ∈ C := by simp
  constructor
  · intro x hx y hy hne
    exact h.clique ((hm x).mp hx) ((hm y).mp hy) (e.injective.ne hne)
  · intro x hx y hy hne
    exact h.outside (mem_compl.mpr (fun m => mem_compl.mp hx ((hm x).mpr m)))
      (mem_compl.mpr (fun m => mem_compl.mp hy ((hm y).mpr m))) (e.injective.ne hne)

theorem realization {d n : ℕ} (hd : 2 ≤ d) (hn : d+1 ≤ n) (hcap : n ≤ capacity d) :
    Occurs d n (n-d) := by
  classical
  let k := d/2+1
  let r := (d+1)/2
  let t := n-k
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hr : 0 < r := by dsimp [r]; omega
  have hs : k+r=d+1 := by dsimp [k,r]; omega
  have hkn : k ≤ n := by omega
  have ht : t+k=n := Nat.sub_add_cancel hkn
  have hh : r ≤ t := by omega
  have hc : t ≤ k*r := by
    rw [balanced_capacity] at hcap
    change n ≤ k*(r+1) at hcap
    rw [mul_add,mul_one] at hcap
    omega
  let f := allocate hr hc
  let g := attachment f
  let e : Fin n ≃ (Fin k ⊕ Fin t) := (Fintype.equivFinOfCardEq (by simpa using (show k+t=n by omega))).symm
  let _ : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  have hdg : g.maxDegree=d := (allocated_degree hk hr hc hh).trans (by omega)
  have hpos : 0 < g.minDegree := attachment_isolate_free f (by simpa using hk)
  let G := g.comap e
  have iso : G ≃g g := SimpleGraph.Iso.comap e g
  have hmin : 0 < G.minDegree := iso.minDegree_eq ▸ hpos
  have H : G.maxDegree=d := iso.maxDegree_eq.trans hdg
  have hp := comap_partition (attachment_partition f) e
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hi := number_formula (G:=G) hp hmin
  rw [H,Fintype.card_fin] at hi
  exact ⟨G,inferInstance,_,hp,hmin,H,hi⟩

theorem exact_spectrum {d n i : ℕ} (hd : 2 ≤ d) :
    Occurs d n i ↔ d+1 ≤ n ∧ n ≤ capacity d ∧ i=n-d := by
  classical
  constructor
  · rintro ⟨G,dec,C,h,hI,hD,hi⟩
    let _ := dec
    have hn : 0<n := by
      by_contra hn
      have e : n=0 := by omega
      subst n
      have := G.maxDegree_of_subsingleton
      omega
    let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    obtain ⟨h₁,h₂⟩ := order_interval h hI
    exact ⟨by simpa [hD] using h₁,by simpa [hD] using h₂,by simpa [← hi,hD] using number_formula h hI⟩
  · rintro ⟨hlo,hhi,rfl⟩
    exact realization hd hlo hhi

theorem all_orders (d n i : ℕ) :
    Occurs d n i ↔ 0<d ∧ d+1 ≤ n ∧ n ≤ capacity d ∧ i=n-d := by
  classical
  by_cases hd : 2 ≤ d
  · rw [exact_spectrum hd]
    omega
  constructor
  · rintro ⟨G,dec,C,h,hI,hD,hi⟩
    let _ := dec
    have hdpos : 0<d := hD ▸ (hI.trans_le G.minDegree_le_maxDegree)
    have hn : 0<n := by
      by_contra hn
      have he : n=0 := by omega
      subst n
      have := G.minDegree_of_subsingleton
      omega
    let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    obtain ⟨h₁,h₂⟩ := order_interval h hI
    exact ⟨hdpos,by simpa [hD] using h₁,by simpa [hD] using h₂,by simpa [hD,← hi] using number_formula h hI⟩
  · rintro ⟨hpos,hn,hcap,rfl⟩
    have he : d=1 := by omega
    subst d
    norm_num [capacity] at hcap
    have hN : n=2 := by omega
    subst n
    let g : SimpleGraph (Fin 2) := ⊤
    have h : Partition g univ := by
      constructor
      · intro x _ y _ hxy
        exact hxy
      · simp
    have hmin : 0 < g.minDegree := by simp [g,SimpleGraph.minDegree_top]
    have hmax : g.maxDegree=1 := by simp [g,SimpleGraph.maxDegree_top]
    exact ⟨g,inferInstance,univ,h,hmin,hmax,by simpa [hmax] using number_formula h hmin⟩

#print axioms Arxiv.«2107.00295».SplitSpectrum.all_orders
#print axioms Arxiv.«2107.00295».SplitSpectrum.realization
#print axioms Arxiv.«2107.00295».SplitSpectrum.exact_spectrum

end Arxiv.«2107.00295».SplitSpectrum
