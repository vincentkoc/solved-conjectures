import Green33TilingFiberCensus

/-! The number of sums of distinct labels is bounded by both the
unordered-pair count and the cardinality of a quotient fibre. -/
namespace Green33TilingObstruction
open Finset
open scoped Classical Pointwise
variable {G:Type*} [AddCommGroup G]

noncomputable def offSums (S:Finset G):Finset G:=
  S.offDiag.image (fun v:G×G=>v.1+v.2)

theorem off_cap (S:Finset G) : 2*(offSums S).card+S.card≤S.card^2 := by
  let f (v:G×G):G:=v.1+v.2
  have each (z:G) (hz:z∈offSums S) : 2≤(S.offDiag.filter (fun v=>f v=z)).card:=by
    obtain ⟨⟨a,b⟩,mem,eq⟩:=mem_image.mp hz
    obtain ⟨ha,hb,apart⟩:=mem_offDiag.mp mem
    apply one_lt_card.mpr
    refine ⟨(a,b),mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hb,apart⟩,eq⟩,
      (b,a),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb,ha,apart.symm⟩,(add_comm b a).trans eq⟩,?_⟩
    exact fun h=>apart (congrArg Prod.fst h)
  have sum:=sum_le_sum each
  have fibers : (∑ z∈offSums S,(S.offDiag.filter (fun v=>f v=z)).card)= (S.offDiag.filter (fun v=>f v∈offSums S)).card := sum_card_fiberwise_eq_card_filter S.offDiag (offSums S) f
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,fibers] at sum
  have upper:=card_filter_le S.offDiag (fun v=>f v∈offSums S)
  rw [offDiag_card] at upper
  have le:=Nat.le_mul_self S.card
  rw [pow_two];omega

theorem self_cap (S:Finset G) : 2*(S+S).card≤S.card^2+S.card := by
  let D:=S.image (fun a=>a+a)
  have incl:S+S⊆offSums S∪D:=by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp hx
    by_cases h:a=b
    · subst b;exact mem_union_right _ (mem_image_of_mem _ ha)
    exact mem_union_left _ (mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,h⟩,rfl⟩)
  have le:=(card_le_card incl).trans (card_union_le _ _)
  have d:D.card≤S.card:=card_image_le
  have h:=off_cap S
  omega

variable [Fintype G] {K:Type*} [AddCommGroup K] [Fintype K]

theorem quotient_card (π:G→+K) (onto:Function.Surjective π) (r:K):
    Fintype.card K * fiberMass π r=Fintype.card G := by
  calc
    _ = ∑ s:K,fiberMass π s := by simp only [quotient_mass π onto _ r,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
    _ = _ := by
      unfold fiberMass
      rw [sum_comm]
      simp

theorem section_cap (π:G→+K) (onto:Function.Surjective π) (S:Finset G) (r:K)
    (one:∀ a∈S,π a=r) :
    ((offSums S).card:ℝ) ≤ S.card*Real.sqrt ((Fintype.card G:ℝ)/(2*Fintype.card K)) := by
  let U:=offSums S
  have sub:U⊆univ.filter (fun x=>π x=r+r):=by
    intro z hz
    obtain ⟨⟨a,b⟩,h,rfl⟩:=mem_image.mp hz
    obtain ⟨ha,hb,_⟩:=mem_offDiag.mp h
    exact mem_filter.mpr ⟨mem_univ _,by simp only [map_add,one a ha,one b hb]⟩
  have l:U.card≤fiberMass π (r+r):=by
    rw [←card_fiberMass,Fintype.card_subtype];exact card_le_card sub
  have c:=Nat.mul_le_mul_left (Fintype.card K) l
  rw [quotient_card π onto] at c
  have bound:(Fintype.card K:ℝ)*U.card≤Fintype.card G:=by exact_mod_cast c
  have pairs:2*(U.card:ℝ)≤(S.card:ℝ)^2:=by exact_mod_cast (Nat.le_add_right ..).trans (off_cap S)
  have kp:(0:ℝ)<Fintype.card K:=by exact_mod_cast Fintype.card_pos
  have a:(U.card:ℝ)≤(Fintype.card G:ℝ)/(Fintype.card K):=(le_div_iff₀ kp).mpr (by simpa only [mul_comm] using bound)
  have b:(U.card:ℝ)≤S.card^2/2:=by linarith only [pairs]
  have product:=mul_le_mul a b (by positivity) (by positivity)
  have pos:0≤(Fintype.card G:ℝ)/(2*Fintype.card K):=by positivity
  have square:=Real.sq_sqrt pos
  have reduce:(Fintype.card G:ℝ)/(Fintype.card K)*(S.card^2/2)=(S.card:ℝ)^2*((Fintype.card G:ℝ)/(2*Fintype.card K)):=by ring
  rw [reduce,←square,←mul_pow] at product
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp (by simpa only [sq] using product)

#print axioms off_cap
#print axioms self_cap
#print axioms section_cap
end Green33TilingObstruction
