import Green33ConsistentLiftRows

/-! The two strict pairs and their parity equation are intrinsic on regular rows. -/
open Finset Green33ApproximateCovers
open scoped BigOperators Pointwise
namespace Green33TwoSheetTrades
variable {m : ℕ+}

def pairRow (B : Finset (ZMod m)) (c : ZMod m) : Finset (Finset (ZMod m)) :=
  (B.powersetCard 2).filter fun p => pairSum p=c

def rowIncidence (B : Finset (ZMod m)) (c : ZMod m) : ZMod m → ZMod 2 :=
  ∑ p ∈ pairRow B c, ∑ x ∈ p, Pi.single x 1

def rowTarget (B : Finset (ZMod m)) (c : ZMod m) : ZMod 2 :=
  1+∑ p ∈ pairRow B c, if (∑ x ∈ p,x.val) < m.val then 0 else 1

/-- The quotient supplies both pairs of every retained row and the
right-hand side of every parity equation. -/
def passes (B S : Finset (ZMod m)) : Prop :=
  (∀ c∈S, (pairRow B c).card=2) ∧ ∀ D ⊆ S,
    (∑ c ∈ D,rowIncidence B c)=0 → (∑ c ∈ D,rowTarget B c)=0

private theorem pair_mem {B : Finset (ZMod m)} {a b c : ZMod m} (ha : a∈B) (hb : b∈B)
    (ne : a≠b) (eq : a+b=c) : {a,b}∈pairRow B c := by
  apply mem_filter.mpr
  exact ⟨mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb),by simp [ne]⟩,by simp [pairSum,ne,eq]⟩

private theorem distinct_pairs (r : FourLabels (ZMod m)) (f : ZMod m → ZMod 2)
    {B : Finset (ZMod m)} {c : ZMod m} (ok : legal r B c) (sol : r.read f=target r) :
    ({r.a,r.b} : Finset _)≠{r.d,r.e} := by
  obtain ⟨_,_,_,_,ab,de,e₁,e₂⟩ := ok
  have ne := (different_iff r f (e₁.trans e₂.symm)).mpr sol
  intro eq
  have h := congrArg (fun p : Finset (ZMod m) => ∑ x ∈ p,liftOne f x) eq
  exact ne (by simpa only [sum_pair ab,sum_pair de] using h)

private theorem pair_subset {B : Finset (ZMod m)} {c : ZMod m} {r : FourLabels (ZMod m)}
    (ok : legal r B c) : ({{r.a,r.b},{r.d,r.e}} : Finset (Finset (ZMod m))) ⊆ pairRow B c := by
  obtain ⟨ha,hb,hd,he,ab,de,e₁,e₂⟩ := ok
  exact insert_subset (pair_mem ha hb ab e₁) (singleton_subset_iff.mpr (pair_mem hd he de e₂))

/-- Every simultaneously satisfied row consumes two different pairs. -/
theorem two_slots {B S : Finset (ZMod m)} (ok : consistentRows B S) :
    ∀ c∈S, 2 ≤ (pairRow B c).card := by
  obtain ⟨r,legal',checks⟩ := ok
  obtain ⟨f,sol⟩ := (parity_alternative r _).mpr checks
  intro c hc
  let i : S := ⟨c,hc⟩
  have ne := distinct_pairs (r i) f (legal' i) (sol i)
  have n := card_le_card (pair_subset (legal' i))
  simpa [ne] using n

/-- The number of extra choices of pairs is charged to the strict
pair budget. This bounds the number of certified rows with >2 pairs. -/
theorem crowded_budget {B S : Finset (ZMod m)} (ok : consistentRows B S) :
    2*S.card + (S.filter fun c => (pairRow B c).card≠2).card ≤ B.card.choose 2 := by
  classical
  have total : ∑ c : ZMod m,(pairRow B c).card=B.card.choose 2 := by
    simpa [pairRow] using sum_card_fiberwise_eq_card_filter (B.powersetCard 2) (univ : Finset (ZMod m)) pairSum
  rw [←total]
  apply le_trans _ (sum_le_univ_sum_of_nonneg (s:=S) (fun c => Nat.zero_le (pairRow B c).card))
  rw [card_filter,show 2*S.card=∑ _ ∈ S,2 from by simp [Nat.mul_comm],←sum_add_distrib]
  apply sum_le_sum
  intro c hc
  have n := two_slots ok c hc
  split <;> omega

private theorem extract_row {B : Finset (ZMod m)} {c : ZMod m} (two : (pairRow B c).card=2) :
    ∃ r : FourLabels (ZMod m), legal r B c ∧
      ({r.a,r.b} : Finset _)≠{r.d,r.e} ∧ pairRow B c={{r.a,r.b},{r.d,r.e}} := by
  obtain ⟨p,q,pq,eq⟩ := card_eq_two.mp two
  have hp : p∈pairRow B c := by rw [eq]; simp
  have hq : q∈pairRow B c := by rw [eq]; simp
  obtain ⟨ps,pc⟩ := mem_filter.mp hp
  obtain ⟨qs,qc⟩ := mem_filter.mp hq
  obtain ⟨subp,np⟩ := mem_powersetCard.mp ps
  obtain ⟨subq,nq⟩ := mem_powersetCard.mp qs
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp np
  obtain ⟨d,e,de,rfl⟩ := card_eq_two.mp nq
  refine ⟨⟨a,b,d,e⟩,⟨subp (by simp),subp (by simp),subq (by simp),subq (by simp),ab,de,?_,?_⟩,pq,eq⟩
  · simpa [pairSum,ab] using pc
  · simpa [pairSum,de] using qc

private theorem row_values {B : Finset (ZMod m)} {c : ZMod m} {r : FourLabels (ZMod m)}
    (ok : legal r B c) (ne : ({r.a,r.b} : Finset _)≠{r.d,r.e}) (eq : pairRow B c={{r.a,r.b},{r.d,r.e}}) :
    rowIncidence B c=r.incidence ∧ rowTarget B c=target r := by
  obtain ⟨_,_,_,_,ab,de,_,_⟩ := ok
  simp only [rowIncidence,rowTarget,eq,sum_pair ne,sum_pair ab,sum_pair de,FourLabels.incidence,target,carry]
  constructor <;> abel

theorem passes_iff {B S : Finset (ZMod m)} (two : ∀ c∈S, (pairRow B c).card=2) :
    passes B S ↔ consistentRows B S := by
  classical
  have transfer (r : S → FourLabels (ZMod m)) (ident : ∀ i : S, rowIncidence B i=(r i).incidence ∧ rowTarget B i=target (r i)) :
      (∀ D ⊆ S, (∑ c ∈ D,rowIncidence B c)=0 → (∑ c ∈ D,rowTarget B c)=0) ↔
      (∀ E : Finset S, (∑ i ∈ E,(r i).incidence)=0 → (∑ i ∈ E,target (r i))=0) := by
    have inc (E : Finset S) : (∑ c ∈ E.map (Function.Embedding.subtype _),rowIncidence B c)=∑ i ∈ E,(r i).incidence := by
      rw [sum_map]; apply sum_congr rfl; exact fun i _ => (ident i).1
    have val (E : Finset S) : (∑ c ∈ E.map (Function.Embedding.subtype _),rowTarget B c)=∑ i ∈ E,target (r i) := by
      rw [sum_map]; apply sum_congr rfl; exact fun i _ => (ident i).2
    constructor
    · intro h E zero
      rw [←val]
      apply h _ (by intro c hc; obtain ⟨i,_,rfl⟩ := mem_map.mp hc; exact i.property)
      rwa [inc]
    · intro h D sub zero
      let E : Finset S := D.preimage (Function.Embedding.subtype _) Subtype.val_injective.injOn
      have eq : E.map (Function.Embedding.subtype _)=D := by
        ext c
        constructor
        · intro hc; obtain ⟨i,hi,rfl⟩ := mem_map.mp hc; exact mem_preimage.mp hi
        · intro hc; exact mem_map.mpr ⟨⟨c,sub hc⟩,mem_preimage.mpr hc,rfl⟩
      rw [←eq,val]
      apply h; rwa [←inc,eq]
  constructor
  · intro passed
    choose r ok diff eq using fun i : S => extract_row (two i i.property)
    exact ⟨r,ok,(transfer r (fun i => row_values (ok i) (diff i) (eq i))).mp passed.2⟩
  · rintro ⟨r,ok,checks⟩
    obtain ⟨f,sol⟩ := (parity_alternative r _).mpr checks
    apply And.intro two ((transfer r ?_).mpr checks)
    intro i
    have ne := distinct_pairs (r i) f (ok i) (sol i)
    have eq := eq_of_subset_of_card_le (pair_subset (ok i)) (by rw [two _ i.property]; simp [ne])
    exact row_values (ok i) ne eq.symm
#print axioms two_slots
#print axioms crowded_budget
#print axioms passes_iff
end Green33TwoSheetTrades
