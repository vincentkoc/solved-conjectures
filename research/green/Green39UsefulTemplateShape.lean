import Green39NearPeriodProgression

/-! # Stable geometry of every positive-confidence fixed covering template -/

open Finset Real Filter Topology Green39TemplateLossProfile Green39TemplateBudgetScale
open Green39ProgressionErosion Green39WindowDisagreement Green39IndependentSliceProbability
open Green39CouponWindowScale
open scoped Classical Pointwise

namespace Green39UsefulTemplateShape

private theorem loss_eq {p : ℕ} (T : Finset (ZMod p)) (v : ZMod p) :
    defect T v=(T \ (v +ᵥ T)).card := by
  have eq := card_sdiff_add_card_inter T (v +ᵥ T)
  rw [card_inter_vadd] at eq
  unfold defect
  omega

/-- Editing e sites changes the one-sided translation loss by at most e. -/
theorem edit_loss {p : ℕ} [NeZero p] (T S : Finset (ZMod p)) (v : ZMod p) :
    defect T v ≤ (edits T S).card + defect S v := by
  have sub : T \ (v +ᵥ T) ⊆ (T \ S) ∪ ((S \ (v +ᵥ S)) ∪ (v +ᵥ (S \ T))) := by
    intro x hx
    obtain ⟨inside,out⟩ := mem_sdiff.mp hx
    by_cases hs : x∈S
    · apply mem_union_right
      by_cases hv : x∈v +ᵥ S
      · obtain ⟨y,hy,rfl⟩ := mem_vadd_finset.mp hv
        apply mem_union_right
        exact mem_vadd_finset.mpr ⟨y,mem_sdiff.mpr ⟨hy,fun h => out (mem_vadd_finset.mpr ⟨y,h,rfl⟩)⟩,rfl⟩
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hs,hv⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨inside,hs⟩)
  have parts : (edits T S).card = (T \ S).card+(S \ T).card := by
    apply card_union_of_disjoint
    exact disjoint_left.mpr fun _ h g => (mem_sdiff.mp h).2 (mem_sdiff.mp g).1
  have outer := (card_le_card sub).trans (card_union_le ..)
  have inner := card_union_le (S \ (v +ᵥ S)) (v +ᵥ (S \ T))
  rw [card_vadd_finset] at inner
  rw [loss_eq,loss_eq,parts]
  omega

theorem edit_steps {p : ℕ} [NeZero p] (T S : Finset (ZMod p)) (d : ZMod p) (i : ℕ) :
    (ends T (i • d)).card ≤ (edits T S).card+i*(ends S d).card := by
  have shifts (j : ℕ) : defect S (j • d) ≤ j*defect S d := by
    induction j with
    | zero => simp [loss_eq]
    | succ j ih =>
      rw [succ_nsmul,Nat.succ_mul]
      exact (Green39NearPeriodAddition.triangle ..).trans (Nat.add_le_add_right ih _)
  rw [Green39CyclicEndCatalogue.ends_defect,Green39CyclicEndCatalogue.ends_defect]
  exact (edit_loss T S _).trans (Nat.add_le_add_left (shifts i) _)

#print axioms edit_loss
#print axioms edit_steps

/-- At the fixed-template prime window every template with positive confidence has
only linearly many edits from a set with boundedly many cyclic runs. Its effective
periods occupy a short progression with the same direction. -/
theorem shape (c ρ : ℝ) (rp : 0<ρ) : ∃ D R C : ℕ, 0<D ∧ ∀ᶠ k : ℕ in atTop,
    ∀ (p : ℕ) [NeZero p], p.Prime → p.sqrt=k → ∀ T : Finset (ZMod p),
      (T.card:ℝ) ≤ k*(log k+c) → ρ ≤ chance (fun A => A+T=univ) k →
      ∃ d : ZMod p, d≠0 ∧ ∃ (x : ZMod p) (length : ℕ) (S : Finset (ZMod p)),
        near T (D*k) ⊆ x +ᵥ interval d length ∧ length ≤ C*k ∧
        (ends S d).card ≤ R ∧ (edits T S).card ≤ C*k := by
  obtain ⟨D,dp,many⟩ := Green39EffectiveTemplatePeriods.many c ρ rp
  obtain ⟨ξ,xip,inv⟩ := Green39NearPeriodProgression.finite
  let α := ρ*exp (-c)/4
  have ap : 0<α := by dsimp [α]; positivity
  obtain ⟨K,hK⟩ := exists_nat_ge (1/α)
  have one : 1≤(K:ℝ)*α := (div_le_iff₀ ap).mp hK
  let N := 201*D*K
  let A := 2^N*D
  let b := fun k : ℕ => ((2*A:ℕ):ℝ)*(k:ℝ)
  have below : Tendsto (fun k : ℕ => b k/(k:ℝ)-log k) atTop atBot := by
    have h := (tendsto_neg_atTop_atBot.comp log_top).atBot_add (tendsto_const_nhds (x:=((2*A:ℕ):ℝ)))
    apply (show Tendsto (fun k : ℕ => -log k+((2*A:ℕ):ℝ)) atTop atBot from h).congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with k kp
    have kn : (k:ℝ)≠0 := by exact_mod_cast (show k≠0 by omega)
    simp [b,kn]; ring
  have short := Green39PrimeCompositeSeparation.vanishing below rp
  refine ⟨D,40*K*A,16*A,dp,?_⟩
  filter_upwards [many,short,range_budget c,eventually_ge_atTop (40*K+1),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (4*(A:ℝ)/ξ)]
    with k mass noShort bounds large sparse
  intro p inst hp root T size prob
  have probWith (eqv : DecidableEq (ZMod p)) :
      letI : DecidableEq (ZMod p) := eqv
      ρ ≤ chance (fun A : Finset (ZMod p) => A+T=univ) k := by
    have same : eqv = ZMod.decidableEq p := Subsingleton.elim _ _
    subst eqv
    exact prob
  let H := near T (D*k)
  have kr : 0<(k:ℝ) := by exact_mod_cast bounds.1
  have weight : α*k ≤ (H.card:ℝ) := mass p hp root T size (probWith (Classical.decEq _))
  have kh : k ≤ K*H.card := by
    have r : (k:ℝ) ≤ (K:ℝ)*H.card := calc
      _ = (1:ℝ)*(k:ℝ) := by ring
      _ ≤ ((K:ℝ)*α)*k := mul_le_mul_of_nonneg_right one kr.le
      _ = (K:ℝ)*(α*k) := mul_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left weight (Nat.cast_nonneg K)
    exact_mod_cast r
  have fat : 40≤H.card := by
    by_contra! tiny
    have := Nat.mul_le_mul_left K tiny.le
    omega
  have sq : k^2≤p := root ▸ Nat.sqrt_le' p
  have fit : 2*T.card≤p := (Nat.mul_le_mul_left 2 (Nat.le_floor size)).trans (bounds.2.2.trans sq)
  have room : 2*A*k ≤ T.card := by
    by_contra! small
    have sm : (T.card:ℝ) ≤ b k := by dsimp [b]; exact_mod_cast small.le
    exact (noShort p hp root T sm).not_ge (probWith (Classical.decEq _))
  have sparse' : ((4*A*k:ℕ):ℝ) ≤ ξ*p := by
    have left := mul_le_mul_of_nonneg_right ((div_le_iff₀ xip).mp sparse) kr.le
    have right := mul_le_mul_of_nonneg_left (show (k:ℝ)^2≤p by exact_mod_cast sq) xip.le
    push_cast
    nlinarith only [left,right]
  have dens : 200*(D*k) < (50+N)*H.card := by
    have step := Nat.mul_le_mul_left (200*D) kh
    dsimp [N]
    nlinarith only [step,fat,Nat.zero_le (D*K*H.card)]
  have hz : 0 ∈ H := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have z : defect T 0=0 := by simp [loss_eq]
    rw [z]
    exact Nat.mul_pos dp bounds.1
  obtain ⟨d,nz,x,len,n,S,incl,lenbd,np,cap,_,endsbd,editbd⟩ :=
    inv p hp T (D*k) N hz fat (by simpa [A,Nat.mul_assoc] using room) fit dens
      (by simpa [A,Nat.mul_assoc] using sparse')
  refine ⟨d,nz,x,len,S,incl,?_,?_,?_⟩
  · have b' : len ≤ 8*(A*k) := by simpa [A,Nat.mul_assoc] using lenbd
    rw [Nat.mul_assoc]
    omega
  · apply Nat.le_of_mul_le_mul_left _ np
    calc
      _ ≤ A*k := by simpa [A,Nat.mul_assoc] using endsbd
      _ ≤ A*(K*(40*n)) := Nat.mul_le_mul_left _ (kh.trans (Nat.mul_le_mul_left _ cap))
      _ = _ := by ring
  · simpa [A,Nat.mul_assoc] using editbd

private theorem backward_runs {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (proper : S≠univ)
    (d : ZMod p) (nz : d≠0) : ∃ ℓ : ZMod p → ℕ,
      S=(ends S d).biUnion (fun z => z +ᵥ interval (-d) (ℓ z)) := by
  obtain ⟨u,hu⟩ : ∃ u,u∉S := by
    by_contra! full
    exact proper (eq_univ_of_forall full)
  have miss (z e : ZMod p) (ne : e≠0) : ∃ i : ℕ, z+i • e ∉ S := by
    refine ⟨((u-z)/e).val,?_⟩
    have eq : z+((u-z)/e).val • e=u := by simp [nsmul_eq_mul,div_mul_cancel₀ _ ne]
    simpa only [eq] using hu
  let ℓ := fun z => Nat.find (miss z (-d) (neg_ne_zero.mpr nz))
  refine ⟨ℓ,subset_antisymm ?_ ?_⟩
  · intro x hx
    let a := Nat.find (miss x d nz)
    have out : x+a • d∉S := Nat.find_spec (miss x d nz)
    have first (i : ℕ) (hi : i<a) : x+i • d∈S := by
      by_contra fail
      exact Nat.find_min (miss x d nz) hi fail
    have pos : 0<a := by
      by_contra! h
      have eq : a=0 := by omega
      simp [eq,hx] at out
    let z := x+(a-1) • d
    have succ : a-1+1=a := by omega
    have endpt : z∈ends S d := by
      refine mem_filter.mpr ⟨first _ (by omega),?_⟩
      dsimp [z]
      rw [add_assoc,←succ_nsmul,succ]
      exact out
    have back : a-1<ℓ z := by
      by_contra! late
      have sum : a-1-ℓ z+ℓ z=a-1 := by omega
      have eq : z+ℓ z • (-d)=x+(a-1-ℓ z) • d := calc
        _ = (x+((a-1-ℓ z)+ℓ z) • d)+ℓ z • (-d) := by rw [sum]
        _ = _ := by simp only [add_nsmul,smul_neg]; abel
      have outside := Nat.find_spec (miss z (-d) (neg_ne_zero.mpr nz))
      change z+ℓ z • (-d)∉S at outside
      exact outside (eq.symm ▸ first _ (by omega))
    exact mem_biUnion.mpr ⟨z,endpt,mem_vadd_finset.mpr ⟨(a-1) • (-d),
      mem_image.mpr ⟨a-1,mem_range.mpr back,rfl⟩,by simp [z,vadd_eq_add]⟩⟩
  · intro y hy
    obtain ⟨z,_,mem⟩ := mem_biUnion.mp hy
    obtain ⟨w,hw,rfl⟩ := mem_vadd_finset.mp mem
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    by_contra bad
    exact Nat.find_min (miss z (-d) (neg_ne_zero.mpr nz)) (mem_range.mp hi) bad

/-- A cyclic shape with r directed ends is a union of at most r+1 intervals in
that direction. The extra interval allows the whole cyclic group. -/
theorem runs_as_intervals {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) {d : ZMod p} (nz : d≠0) :
    ∃ (B : Finset (ZMod p)) (ℓ : ZMod p → ℕ), B.card≤(ends S d).card+1 ∧
      S=B.biUnion (fun z => z +ᵥ interval d (ℓ z)) := by
  by_cases full : S=univ
  · refine ⟨{0},fun _ => p,by simp,?_⟩
    rw [full]
    ext x
    simp only [mem_univ, singleton_biUnion,zero_vadd,true_iff]
    refine mem_image.mpr ⟨(x/d).val,mem_range.mpr (ZMod.val_lt _),?_⟩
    simp [nsmul_eq_mul,div_mul_cancel₀ _ nz]
  · obtain ⟨ℓ,eq⟩ := backward_runs S full (-d) (neg_ne_zero.mpr nz)
    refine ⟨ends S (-d),ℓ,?_,by simpa only [neg_neg] using eq⟩
    rw [Green39CyclicEndCatalogue.ends_defect,Green39CyclicEndCatalogue.ends_defect,
      Green39DenseStepDifferences.negative]
    omega

#print axioms runs_as_intervals

theorem intervals (c ρ : ℝ) (rp : 0<ρ) : ∃ D R C : ℕ, 0<D ∧ ∀ᶠ k : ℕ in atTop,
    ∀ (p : ℕ) [Fact p.Prime], p.sqrt=k → ∀ T : Finset (ZMod p),
      (T.card:ℝ) ≤ k*(log k+c) → ρ ≤ chance (fun A => A+T=univ) k →
      ∃ d : ZMod p, d≠0 ∧ ∃ (x : ZMod p) (length : ℕ) (B : Finset (ZMod p)) (ℓ : ZMod p → ℕ),
        near T (D*k) ⊆ x +ᵥ interval d length ∧ length≤C*k ∧ B.card≤R ∧
        (edits T (B.biUnion (fun z => z +ᵥ interval d (ℓ z)))).card ≤ C*k := by
  obtain ⟨D,R,C,pos,good⟩ := shape c ρ rp
  refine ⟨D,R+1,C,pos,?_⟩
  filter_upwards [good] with k hk
  intro p inst root T size win
  obtain ⟨d,nz,x,len,S,inside,lenbd,endsbd,err⟩ := hk p (Fact.out : p.Prime) root T size win
  obtain ⟨B,ℓ,count,eq⟩ := runs_as_intervals S nz
  exact ⟨d,nz,x,len,B,ℓ,inside,lenbd,count.trans (Nat.add_le_add_right endsbd 1),eq ▸ err⟩

#print axioms intervals

#print axioms shape

end Green39UsefulTemplateShape
