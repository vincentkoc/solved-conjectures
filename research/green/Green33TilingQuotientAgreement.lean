import Green33TilingPairCaps

/-! A sumset is small when every pair of distinct labels agrees in
some quotient of large order. The number of quotients may grow. -/
namespace Green33TilingObstruction
open Finset
open scoped Classical Pointwise
variable {G:Type*} [AddCommGroup G] [Fintype G] {I:Type*} [Fintype I]
variable {K:I→Type*} [∀ i,AddCommGroup (K i)] [∀ i,Fintype (K i)]

theorem agreeing_sumset (S:Finset G) (π:∀ i,G→+K i) (onto:∀ i,Function.Surjective (π i))
    (agree:∀ a∈S,∀ b∈S,a≠b → ∃ i,π i a=π i b) :
    ((S+S).card:ℝ)≤S.card+S.card*∑ i,Real.sqrt ((Fintype.card G:ℝ)/(2*Fintype.card (K i))) := by
  let part (i:I) (r:K i):=S.filter (fun a=>π i a=r)
  let U (i:I):=univ.biUnion (fun r:K i=>offSums (part i r))
  let D:=S.image (fun a=>a+a)
  have sub:S+S⊆D∪univ.biUnion U:=by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp hz
    by_cases same:a=b
    · subst b;exact mem_union_left _ (mem_image_of_mem _ ha)
    obtain ⟨i,h⟩:=agree a ha b hb same
    apply mem_union_right _;apply mem_biUnion.mpr
    refine ⟨i,mem_univ _,mem_biUnion.mpr ⟨π i b,mem_univ _,?_⟩⟩
    exact mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨mem_filter.mpr ⟨ha,h⟩,mem_filter.mpr ⟨hb,rfl⟩,same⟩,rfl⟩
  have cap (i:I) : ((U i).card:ℝ)≤S.card*Real.sqrt ((Fintype.card G:ℝ)/(2*Fintype.card (K i))):=by
    have union:(U i).card≤∑ r:K i,(offSums (part i r)).card:=card_biUnion_le
    have count:(∑ r:K i,(part i r).card)=S.card:=by
      simpa [part] using sum_card_fiberwise_eq_card_filter S (univ:Finset (K i)) (π i)
    calc
      _ ≤ ∑ r:K i,((offSums (part i r)).card:ℝ) := by exact_mod_cast union
      _ ≤ ∑ r:K i,(part i r).card*Real.sqrt ((Fintype.card G:ℝ)/(2*Fintype.card (K i))) :=
        sum_le_sum (fun r _=>section_cap (π i) (onto i) (part i r) r (fun _ ha=>(mem_filter.mp ha).2))
      _ = _ := by rw [←sum_mul,←Nat.cast_sum,count]
  have raw: (S+S).card≤S.card+∑ i,(U i).card:= (card_le_card sub).trans
    ((card_union_le ..).trans (Nat.add_le_add (card_image_le (s:=S)) card_biUnion_le))
  have real:((S+S).card:ℝ)≤S.card+∑ i,((U i).card:ℝ):=by exact_mod_cast raw
  rw [mul_sum]
  exact real.trans (add_le_add_right (sum_le_sum (fun i _=>cap i)) _)

#print axioms agreeing_sumset
end Green33TilingObstruction
