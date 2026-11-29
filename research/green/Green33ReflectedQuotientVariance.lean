import Green33TilingKernelDiscrepancy

/-! A complete difference cover by two reflected sets controls the
variance of each set's occupancies modulo every quotient kernel. -/
namespace Green33ParityVariance
open Finset Green33TotientObstruction Green33TilingObstruction
open scoped Pointwise Classical
variable {G K:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup K] [Fintype K]

omit [Fintype G] [DecidableEq G] in
private theorem target_mono (A:Finset G) {E T:Finset G} (sub:E⊆T) :
    (targetPairs A E).card≤(targetPairs A T).card := by
  apply card_le_card
  intro v h
  exact mem_targetPairs.mpr ⟨(mem_targetPairs.mp h).1,sub (mem_targetPairs.mp h).2⟩

theorem two_set_charge (A B T:Finset G) (s t:G) (ra:reflected A s) (rb:reflected B t)
    (cover:(A-A)∪(B-B)=univ) :
    2*T.card≤(targetPairs A T).card+(targetPairs B T).card+A.card+B.card := by
  let E:=T.filter (fun x=>x∈A-A)
  let F:=T.filter (fun x=>x∉A-A)
  have ac:=difference_charge A E s ra (fun _ h=>mem_sub.mp (mem_filter.mp h).2)
  have bc:=difference_charge B F t rb (fun x h=>by
    have mem:x∈(A-A)∪(B-B):=cover ▸ mem_univ x
    exact mem_sub.mp ((mem_union.mp mem).resolve_left (mem_filter.mp h).2))
  have a:=target_mono A (filter_subset (fun x=>x∈A-A) T)
  have b:=target_mono B (filter_subset (fun x=>x∉A-A) T)
  have eq:E.card+F.card=T.card:=card_filter_add_card_filter_not (fun x=>x∈A-A)
  change (targetPairs A E).card≤_ at a
  change (targetPairs B F).card≤_ at b
  omega

private theorem pair_partition (A J:Finset G) :
    (targetPairs A J).card+(targetPairs A Jᶜ).card=A.card^2 := by
  have e:targetPairs A Jᶜ=(A×ˢA).filter (fun v=>v.1-v.2∉J):=by
    ext v;simp [targetPairs]
  rw [e, targetPairs,card_filter_add_card_filter_not,card_product,pow_two]

/-- The variance numerator uses integer scaling by the order of the source
group. This keeps the expected kernel mass as an integer in every quotient. -/
theorem kernel_variance (A B:Finset G) (s t:G) (ra:reflected A s) (rb:reflected B t)
    (card:Fintype.card G=A.card*B.card) (cover:(A-A)∪(B-B)=univ) (π:G→+K) (onto:Function.Surjective π) :
    let J:=univ.filter (fun x:G=>π x=0)
    let V:ℤ:=(Fintype.card G:ℤ)*(targetPairs A J).card-(A.card:ℤ)^2*J.card
    0≤V ∧ V≤(Fintype.card G:ℤ)*(((A.card:ℤ)-B.card)^2+A.card+B.card) := by
  let J:=univ.filter (fun x:G=>π x=0)
  have j:J.card=fiberMass π 0:=by rw [←card_fiberMass,Fintype.card_subtype]
  have order:=quotient_card π onto 0
  rw [←j] at order
  have apart:∀ x∈Jᶜ,π x≠0:=by simp [J]
  have ac:=pair_partition A J
  have bc:=pair_partition B J
  have cap:=two_set_charge A B Jᶜ s t ra rb cover
  have whole:=card_compl_add_card J
  have ge (Y:Finset G) : Y.card^2 ≤ Fintype.card K*(targetPairs Y J).card := by
    have rest:=quotient_pair_cap Y Jᶜ π apart
    have sum:=congrArg (Fintype.card K*·) (pair_partition Y J)
    rw [Nat.mul_add] at sum
    omega
  have lo:=ge A
  have other:=ge B
  zify at cap ac bc whole card order lo other
  let k:ℤ:=Fintype.card K
  have pos:0<k:=by dsimp [k];exact_mod_cast (Fintype.card_pos (α:=K))
  have out: k*(targetPairs A J).card-(A.card:ℤ)^2≤k*(((A.card:ℤ)-B.card)^2+A.card+B.card):=by
    have total:(targetPairs A J).card+(targetPairs B J).card ≤
        (2:ℤ)*J.card+((A.card:ℤ)-B.card)^2+A.card+B.card:=by
      nlinarith only [cap,ac,bc,whole,card]
    have mult:=mul_le_mul_of_nonneg_left total pos.le
    dsimp only [k] at mult ⊢
    nlinarith only [mult,other,order,card]
  have lower:=mul_nonneg (sub_nonneg.mpr lo) (show 0≤(J.card:ℤ) by positivity)
  have upper:=mul_le_mul_of_nonneg_right out (show 0≤(J.card:ℤ) by positivity)
  change 0≤(Fintype.card G:ℤ)*(targetPairs A J).card-(A.card:ℤ)^2*J.card ∧ _
  dsimp only [k] at upper
  constructor <;> nlinarith only [lower,upper,order]

#print axioms two_set_charge
#print axioms kernel_variance
end Green33ParityVariance
