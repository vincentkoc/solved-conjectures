import Green39ProgressionWindowGeometry
import Green39WindowOverlapEstimate

/-! # The zero-gap probability for several cyclic directions on a Bernoulli sample -/

open Finset Real Green39DirectedGapMarks Green39ProgressionWindowGeometry Green39DirectionIntersections
open Green39MarkedWindowLaw Green39WindowOverlapEstimate Green39GapConditioning Green39GapInfluences
open Green39WeightedSubsetAverage Green39IndependentHitting
open scoped Classical Pointwise

namespace Green39ProgressionGapEstimate

variable {p m : ℕ} [Fact p.Prime]

abbrev Key (p : ℕ) := ZMod p × ZMod p

def keys (D : Finset (ZMod p)) : Finset (Key p) := D ×ˢ univ
noncomputable def block (m : ℕ) (i : Key p) := window i.2 i.1 m

private theorem degree (D : Finset (ZMod p)) (nz : 0∉D) (room : m<p)
    (i : Key p) (hi : i∈keys D) :
    ∃ C : Finset (Key p), C.card ≤ 2*D.card*m ∧
      ∀ j∈keys D, i.2∈block m j ∨ j.2∈block m i → j∈C := by
  let out := D ×ˢ (block m i)
  let inc := D.biUnion (fun d => ({d} : Finset (ZMod p)) ×ˢ window i.2 (-d) m)
  refine ⟨out∪inc,?_,?_⟩
  · have dn {d} (hd : d∈D) : d≠0 := fun eq => nz (eq ▸ hd)
    have a : out.card=D.card*m := by rw [card_product,block,size _ (dn (mem_product.mp hi).1) room]
    have b : inc.card≤D.card*m := by
      calc
        _ ≤ _ := card_biUnion_le ..
        _ = ∑ _d∈D,m := by
          apply sum_congr rfl;intro d hd
          rw [card_product,card_singleton,one_mul,size _ (neg_ne_zero.mpr (dn hd)) room]
        _ = _ := by simp
    have h := card_union_le out inc
    rw [a] at h
    rw [Nat.mul_assoc];omega
  · intro j hj conflict
    obtain ⟨jd,_⟩ := mem_product.mp hj
    rcases conflict with a|b
    · apply mem_union_right _
      exact mem_biUnion.mpr ⟨j.1,jd,mem_product.mpr ⟨mem_singleton_self _,reverse a⟩⟩
    · exact mem_union_left _ (mem_product.mpr ⟨jd,b⟩)

private theorem clean (D : Finset (ZMod p)) (nz : 0∉D) (H : ℕ)
    (separate : ∀ d∈D,∀ e∈D,d≠e → 1+overlap (differences p m) (e/d)≤H)
    (i j : Key p) (hi : i∈keys D) (hj : j∈keys D) (ne : j≠i)
    (ab : i.2∉block m j) (ba : j.2∉block m i) : ((block m j)∩(block m i)).card≤H := by
  have di := (mem_product.mp hi).1
  have dj := (mem_product.mp hj).1
  by_cases eq : j.1=i.1
  · have diff : j.2≠i.2 := fun e => ne (Prod.ext eq e)
    have none : ¬((block m j)∩(block m i)).Nonempty := by
      intro yes
      unfold block at yes ab ba
      rw [eq] at yes ab
      exact (nested diff yes).elim ab ba
    simp [not_nonempty_iff_eq_empty.mp none]
  · have dn : j.1≠0 := fun e => nz (e ▸ dj)
    have en : i.1≠0 := fun e => nz (e ▸ di)
    exact (common j.2 i.2 j.1 i.1 dn en).trans (separate _ dj _ di eq)

noncomputable def vacant (D : Finset (ZMod p)) (m : ℕ) (s t : ℝ) : ℝ :=
  avg s t univ fun A => Green39IndependentHitting.mark (marks (keys D) Prod.snd (block m) A=∅)

theorem bound (D : Finset (ZMod p)) (nz : 0∉D) (room : m<p) (H : ℕ)
    (separate : ∀ d∈D,∀ e∈D,d≠e → 1+overlap (differences p m) (e/d)≤H)
    {s t : ℝ} (norm : s+t=1) (sp : 0 ≤ s) (tp : 0 ≤ t) :
    let N := (D.card:ℝ)*p
    let h := s*t^m
    let e := t^(m-H)
    let μ := N*h
    |vacant D m s t-exp (-μ)| ≤ μ*(h+N*(s*e-h)+D.card*e+(2*D.card*m:ℕ)*h) := by
  intro N h e μ
  let S := keys D
  let B := block (p:=p) m
  have dn (i : Key p) (hi : i∈S) : i.1≠0 := fun eq => nz (eq ▸ (mem_product.mp hi).1)
  have sz (i : Key p) (hi : i∈S) : (B i).card=m := size _ (dn i hi) room
  have miss (i : Key p) (hi : i∈S) : i.2∉B i := away _ (dn i hi) room
  have mass : (S.card:ℝ)=N := by simp [S,keys,N,ZMod.card]
  have sum : (∑ i∈S,s*t^(B i).card)=μ := by
    calc
      _ = ∑ _i∈S,h := sum_congr rfl fun i hi => by rw [sz i hi]
      _ = μ := by simp [μ,mass]
  have one := Green39MarkedWindowLaw.bound S Prod.snd B miss norm sp tp
  dsimp only at one
  rw [sum] at one
  apply one.trans
  let rhs := h+N*(s*e-h)+D.card*e+((2*D.card*m:ℕ):ℝ)*h
  have rowB (i : Key p) (hi : i∈S) :
      (s*t^(B i).card)*(s*t^(B i).card+∑ j∈S.erase i,changeProb s t i.2 (B i) j.2 (B j)) ≤ h*rhs := by
    obtain ⟨C,csize,hC⟩ := degree D nz room i hi
    let U := D ×ˢ ({i.2}:Finset (ZMod p))
    have twins (j : Key p) (hj : j∈S) (same : j.2=i.2) : j∈U :=
      mem_product.mpr ⟨(mem_product.mp hj).1,mem_singleton.mpr same⟩
    have q := row S Prod.snd B i hi m H sz miss (fun j hj => clean D nz H separate i j hi hj)
      U C twins hC norm sp tp
    have count : U.card=D.card := by simp [U]
    change _ ≤ S.card*(s*e-h)+U.card*e+C.card*h at q
    rw [mass,count] at q
    rw [sz i hi]
    have hn : 0≤h := by dsimp [h];positivity
    apply mul_le_mul_of_nonneg_left _ hn
    dsimp only [rhs]
    have tail := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr csize : (C.card:ℝ)≤(2*D.card*m:ℕ)) hn
    change h+_≤_
    linarith only [q,tail]
  refine (sum_le_sum rowB).trans_eq ?_
  simp [rhs,μ,mass];ring

#print axioms bound

end Green39ProgressionGapEstimate
