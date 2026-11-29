import Green40RadiusTwoBall

/-! # Exact length thresholds for binary linear codes of covering radius two -/

open Finset Green40 Green40RadiusTwoBall Green33BinaryDirections Green33PowerBasisMinimum
  Green33PowerPatch Green33MultiplicityGraphLift Green33BinaryBasisConstant
open scoped Classical Pointwise

namespace Green40CodeBasisThreshold

/-- A length-N binary code of covering radius at most two and redundancy d. -/
def Feasible (N d : ℕ) : Prop := ∃ V : Submodule (ZMod 2) (𝔽₂ N),
  IsCoveringSubspace N 2 V ∧ Nat.card (𝔽₂ N ⧸ V)=2^d

noncomputable def basisSize (d : ℕ) := minimum (Cube d) false 1

private lemma letter_card (N : ℕ) : (letters N).card ≤ N+1 :=
  (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans_eq (by simp)) 1)

/-- Every quotient of a covering code receives a two-basis from the zero
letter and the N unit coordinate vectors. Repeated syndromes can be removed. -/
theorem basisSize_le_of_code {N d : ℕ} (h : Feasible N d) : basisSize d ≤ N+1 := by
  classical
  obtain ⟨V,cov,ord⟩ := h
  let Q := 𝔽₂ N ⧸ V
  have two (v : Q) : v+v=0 := by
    obtain ⟨x,rfl⟩ := V.mkQ_surjective v
    rw [←map_add,Green33BinaryDirections.cube_two,map_zero]
  obtain ⟨e⟩ := elementary_equiv two cube_two (by rwa [cube_card,←Nat.card_eq_fintype_card])
  let L : 𝔽₂ N →+ Cube d := e.toAddMonoidHom.comp V.mkQ.toAddMonoidHom
  let S := (letters N).image L
  have basis : Basis false 1 S := by
    intro z
    obtain ⟨x,hx⟩ := V.mkQ_surjective (e.symm z)
    have hmem : x∈(V : Set (𝔽₂ N))+hammingBall N 2 := by rw [cov]; trivial
    obtain ⟨v,hv,b,hb,rfl⟩ := hmem
    rw [ball_eq_sum] at hb
    obtain ⟨a,ha,b,hb,rfl⟩ := hb
    have hz : L (v+(a+b))=z := by change e (V.mkQ _)=z; rw [hx,e.apply_symm_apply]
    have hv0 : L v=0 := by change e (V.mkQ v)=0; exact (congrArg e (show V.mkQ v=0 from (Submodule.Quotient.mk_eq_zero V).mpr hv)).trans e.map_zero
    simp only [map_add,hv0,zero_add] at hz
    exact card_pos.mpr ⟨(L a,L b),mem_pairs.mpr
      ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb,hz⟩⟩
  exact (minimum_le basis).trans (card_image_le.trans (letter_card N))

private lemma letter_basis (N : ℕ) (i : Fin N) :
    (Pi.basisFun (ZMod 2) (Fin N)) i = bits {i} := by
  rw [Pi.basisFun_apply]
  ext j
  by_cases eq : j=i <;> simp [bits,eq]

/-- Conversely, translate a minimum basis to contain zero, remove zero and pad
the parity check with zero columns to reach any admissible length. -/
theorem code_of_basisSize_le {N d : ℕ} (hn : basisSize d ≤ N+1) : Feasible N d := by
  classical
  obtain ⟨S,hS,sz⟩ := exists_minimum false (show 1 ≤ Fintype.card (Cube d) from Fintype.card_pos)
  obtain ⟨⟨u,v⟩,hc⟩ := card_pos.mp (hS 0)
  obtain ⟨C,_,cnum,rad⟩ := columns_of_basis cube_two (cover_of_basis cube_two hS)
    ⟨u,(mem_pairs.mp hc).1⟩
  have leN : C.card≤N := by change minimum (Cube d) false 1 ≤ N+1 at hn; omega
  let j : ↥C ↪ Fin N := (Fintype.equivFin ↥C).toEmbedding.trans
    (Fin.castLEEmb (by simpa using leN))
  let col (i : Fin N) : Cube d := if h : ∃ t, j t=i then h.choose.val else 0
  have col_j (x : ↥C) : col (j x)=x.val := by
    have hit : ∃ t, j t=j x := ⟨x,rfl⟩
    exact (dif_pos hit).trans (congrArg Subtype.val (j.injective hit.choose_spec))
  let M : 𝔽₂ N →ₗ[ZMod 2] Cube d := (Pi.basisFun (ZMod 2) (Fin N)).constr (ZMod 2) col
  have image (x) (hx : x∈insert 0 C) : ∃ u∈letters N, M u=x := by
    rcases mem_insert.mp hx with rfl|hc
    · exact ⟨0,by simp [letters],map_zero _⟩
    let t : ↥C := ⟨x,hc⟩
    exact ⟨_,mem_insert_of_mem (mem_image_of_mem _ (mem_univ (j t))),by
      rw [←letter_basis]
      exact ((Pi.basisFun (ZMod 2) (Fin N)).constr_basis (ZMod 2) col (j t)).trans (col_j t)⟩
  have onto (z : Cube d) : ∃ b∈hammingBall N 2, M b=z := by
    by_cases hz : z=0
    · exact ⟨0,show hammingNorm (0:𝔽₂ N)≤2 by simp,by simp [hz]⟩
    obtain ⟨x,hx,y,hy,_,he⟩ := (columns_iff C).mp rad z hz
    obtain ⟨u,hu,eu⟩ := image x hx
    obtain ⟨v,hv,ev⟩ := image y hy
    exact ⟨u+v,by rw [ball_eq_sum]; exact ⟨u,hu,v,hv,rfl⟩,by rw [map_add,eu,ev,he]⟩
  have surj : Function.Surjective M := fun z => by obtain ⟨b,_,eq⟩ := onto z; exact ⟨b,eq⟩
  refine ⟨M.ker,?_,(Nat.card_congr (LinearMap.quotKerEquivOfSurjective M surj).toEquiv).trans ?_⟩
  · ext x
    simp only [Set.mem_univ,iff_true]
    obtain ⟨b,hb,eq⟩ := onto (M x)
    exact ⟨x-b,show M (x-b)=0 by rw [map_sub,eq,sub_self],b,hb,sub_add_cancel ..⟩
  · rw [Nat.card_eq_fintype_card,cube_card]

theorem feasible_iff (N d : ℕ) : Feasible N d ↔ basisSize d ≤ N+1 :=
  ⟨basisSize_le_of_code,code_of_basisSize_le⟩

/-- Forgetting a syndrome coordinate sends an ordinary basis onto a basis. -/
theorem basisSize_mono : Monotone basisSize := by
  apply monotone_nat_of_le_succ
  intro d
  let f (x : Cube (d+1)) : Cube d := fun i => x i.castSucc
  obtain ⟨S,hs,sz⟩ := exists_minimum false (show 1≤Fintype.card (Cube (d+1)) from Fintype.card_pos)
  have basis : Basis false 1 (S.image f) := by
    intro w
    obtain ⟨⟨a,b⟩,hab⟩ := card_pos.mp (hs (Fin.snoc w 0))
    obtain ⟨ha,hb,he⟩ := mem_pairs.mp hab
    change a+b=Fin.snoc w 0 at he
    apply card_pos.mpr
    refine ⟨(f a,f b),mem_pairs.mpr ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb,?_⟩⟩
    change f (a+b)=w
    rw [he]
    ext i
    exact Fin.snoc_castSucc ..
  exact (minimum_le basis).trans (card_image_le.trans_eq sz)

#print axioms basisSize_mono
#print axioms feasible_iff
end Green40CodeBasisThreshold
