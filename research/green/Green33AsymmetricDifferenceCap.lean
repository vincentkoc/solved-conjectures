import Green33AsymmetricMoments

/-! A nonzero difference costs unordered excess away from any designated center. -/
namespace Green33AsymmetricGap
open Finset Green33SidonProfile Green33ReflectionRigidity Green33Multiplicity Green33TailEnergy
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] in
theorem twice_unordered (A : Finset G) (s : G) : reps A s≤2*unorderedReps A s := by
  let X := (A ×ˢ A).filter fun p => p.1+p.2=s
  let Y := A.sym2.filter fun p => Sym2.lift ⟨(·+·),add_comm⟩ p=s
  let f (p:G×G) := Sym2.mk p.1 p.2
  have maps (p) (hp:p∈X) : f p∈Y := by
    obtain ⟨h,e⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mk_mem_sym2_iff.mpr (mem_product.mp h),e⟩
  have cap (u:Sym2 G) (_:u∈Y) : (X.filter (fun v => f v=u)).card≤2 := by
    obtain ⟨a,b⟩ := u
    apply (card_le_card (t:={(a,b),(b,a)}) ?_).trans card_le_two
    rintro ⟨x,y⟩ p
    rcases Sym2.eq_iff.mp (mem_filter.mp p).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  exact card_le_mul_card_image_of_maps_to maps 2 cap

theorem pair_mass (A : Finset G) : ∑ s,unorderedReps A s=(A.card+1).choose 2 := by
  simpa [unorderedReps,card_sym2] using
    sum_card_fiberwise_eq_card_filter A.sym2 (univ : Finset G) (Sym2.lift ⟨(·+·),add_comm⟩)

omit [Fintype G] in
theorem positive_pair (A : Finset G) {s : G} (hit : s∈A+A) : 0<unorderedReps A s := by
  obtain ⟨x,hx,y,hy,e⟩ := mem_add.mp hit
  exact card_pos.mpr ⟨Sym2.mk x y,mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨hx,hy⟩,e⟩⟩

/-- Isolating the central sum charges at most one ordered neighbor to each start. -/
theorem localized_difference (A : Finset G) (full : A+A=univ) (c : G) {t : G} (nt : t≠0) :
    let b := (diffReps A t:ℝ)
    let k := (A.card:ℝ)
    b*(b-2)≤2*(k^2-2*Fintype.card G+unpaired A c+2) := by
  let B := A.filter fun x=>x-t∈A
  let f (p:G×G) := p.1+(p.2-t)
  let X z := B.offDiag.filter fun p=>f p=z
  have cent : (X c).card≤B.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp;exact (mem_offDiag.mp (mem_filter.mp hp).1).1
    · rintro ⟨a,b⟩ ha ⟨v,w⟩ hb e
      dsimp at e;subst v
      have h := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      exact Prod.ext rfl (sub_left_injective (b:=t) (add_left_cancel h))
  have other (z:G) : (X z).card≤4*(unorderedReps A z-1) := by
    rcases (X z).eq_empty_or_nonempty with empty|ne
    · simp [empty]
    obtain ⟨⟨x,y⟩,hp⟩ := ne
    obtain ⟨xy,sum⟩ := mem_filter.mp hp
    obtain ⟨hx,hy,diff⟩ := mem_offDiag.mp xy
    obtain ⟨ax,sx⟩ := mem_filter.mp hx
    obtain ⟨ay,sy⟩ := mem_filter.mp hy
    have two : 1<unorderedReps A z := by
      apply one_lt_card.mpr
      refine ⟨Sym2.mk x (y-t),mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨ax,sy⟩,sum⟩,
        Sym2.mk (x-t) y,mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨sx,ay⟩,?_⟩,?_⟩
      · change (x-t)+y=z
        change x+(y-t)=z at sum
        rw [←sum];abel
      · intro e
        rcases Sym2.eq_iff.mp e with h|h
        · exact nt (by simpa using h.1.symm)
        · exact diff h.1
    have inject : (X z).card≤reps A z := by
      apply card_le_card_of_injOn (fun p => (p.1,p.2-t))
      · intro p h
        obtain ⟨m,e⟩ := mem_filter.mp h
        obtain ⟨l,r,_⟩ := mem_offDiag.mp m
        exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp l).1,(mem_filter.mp r).2⟩,e⟩
      · intro p _ v _ e
        have one := congrArg (fun z:G×G => z.1) e
        have two := congrArg (fun z:G×G => z.2) e
        change p.2-t=v.2-t at two
        exact Prod.ext one (sub_left_injective (b:=t) two)
    have cap := twice_unordered A z
    omega
  have pos (s:G) : 0<unorderedReps A s := positive_pair A (full ▸ mem_univ s)
  have exactSum : (∑ z,(X z).card)=B.card*(B.card-1) := by
    simpa [X,offDiag_card,Nat.mul_sub_one] using sum_card_fiberwise_eq_card_filter B.offDiag (univ:Finset G) f
  have count := sum_erase_add univ (fun z=>(X z).card) (mem_univ c)
  rw [exactSum] at count
  have cap := sum_le_sum (s:=univ.erase c) (fun z _=>other z)
  rw [←mul_sum] at cap
  let loss := ∑ z∈univ.erase c,(unorderedReps A z-1)
  change _≤4*loss at cap
  have b := finish_card A t
  change B.card=diffReps A t at b
  have final : B.card*(B.card-1)≤B.card+4*loss := by omega
  have mass := sum_erase_add univ (fun s=>unorderedReps A s) (mem_univ c)
  rw [pair_mass] at mass
  have aux : loss+(univ.erase c).card=(∑ z∈univ.erase c,unorderedReps A z) := by
    have ones : (univ.erase c).card=∑ _z∈univ.erase c,(1:ℕ) := by simp
    rw [ones]
    dsimp only [loss]
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun z _ => by have := pos z;omega)
  have cg : (univ.erase c).card+1=Fintype.card G := (card_erase_add_one (mem_univ c)).trans card_univ
  have pairs : 2*(A.card+1).choose 2=A.card^2+A.card := by
    apply Nat.cast_injective (R:=ℝ);push_cast [Nat.cast_choose_two];ring
  have core := missing_balance A c
  have centRep := twice_unordered A c
  have numeric : B.card^2+4*Fintype.card G≤2*B.card+2*A.card^2+2*unpaired A c+4 := by
    rw [Nat.mul_sub_one] at final
    simp only [pow_two] at pairs ⊢
    omega
  rw [b] at numeric
  have nr : (diffReps A t:ℝ)^2+4*Fintype.card G≤2*diffReps A t+2*(A.card:ℝ)^2+2*unpaired A c+4 := by
    exact_mod_cast numeric
  dsimp only
  nlinarith only [nr]

#print axioms twice_unordered
#print axioms pair_mass
#print axioms positive_pair
#print axioms localized_difference
end Green33AsymmetricGap
