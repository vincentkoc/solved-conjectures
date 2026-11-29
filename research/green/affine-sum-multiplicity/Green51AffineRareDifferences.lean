import Green51ShellRepresentationCount

/-! # Coordinate influences between two rarely represented directions -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers
open scoped Classical Pointwise
namespace Green51AffinePopularity

noncomputable def agreement {n : ℕ} (A : Finset (Cube n)) (v : Cube n) : Finset (Cube n) :=
  univ.filter fun x => (x∈A ↔ v+x∈A)

noncomputable def boundary {n : ℕ} (A : Finset (Cube n)) (v : Cube n) : Finset (Cube n) :=
  (agreement A v)ᶜ

theorem mem_agreement {n : ℕ} {A : Finset (Cube n)} {v x : Cube n} :
    x∈agreement A v ↔ (x∈A ↔ v+x∈A) := by simp [agreement]

theorem mem_boundary {n : ℕ} {A : Finset (Cube n)} {v x : Cube n} :
    x∈boundary A v ↔ ¬(x∈A ↔ v+x∈A) := by simp [boundary,mem_agreement]

theorem mem_shift {n : ℕ} (A : Finset (Cube n)) (v x : Cube n) :
    x∈A.map (Equiv.addLeft v).toEmbedding ↔ v+x∈A := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_map.mp h
    change v+(v+y)∈A
    simpa [←add_assoc,ZModModule.add_self] using hy
  · intro h
    exact mem_map.mpr ⟨v+x,h,by change v+(v+x)=x;rw [←add_assoc,ZModModule.add_self,zero_add]⟩

theorem agreement_count {n : ℕ} (A : Finset (Cube n)) (v : Cube n) :
    (agreement A v).card+2*A.card=2^n+2*(representatives A v).card := by
  let T := A.map (Equiv.addLeft v).toEmbedding
  have match_ : A∩T=representatives A v := by
    ext x
    simp only [T,Finset.mem_inter,mem_shift,representatives,Finset.mem_filter]
  have both : agreement A v=(A∩T)∪(A∪T)ᶜ := by
    ext x
    simp only [mem_agreement,mem_union,mem_inter,mem_compl,T,mem_shift]
    tauto
  have dis : Disjoint (A∩T) (A∪T)ᶜ := by
    apply disjoint_left.mpr
    intro x h k
    exact (mem_compl.mp k) (mem_union_left _ (mem_inter.mp h).1)
  have count := card_union_add_card_inter A T
  have sz : T.card=A.card := card_map _
  have N : Fintype.card (Cube n)=2^n := by simp [Cube]
  rw [both,card_union_of_disjoint dis,card_compl,N,match_]
  rw [match_] at count
  have cap : (A∪T).card ≤ 2^n := by simpa only [←N] using card_le_univ (A∪T)
  omega

theorem boundary_le_agreements {n : ℕ} (A : Finset (Cube n)) (v w : Cube n) :
    (boundary A (v+w)).card ≤ (agreement A v).card+(agreement A w).card := by
  let T := (agreement A w).map (Equiv.addLeft v).toEmbedding
  have le : boundary A (v+w)⊆agreement A v∪T := by
    intro x hx
    by_contra! no
    have fail := mem_boundary.mp hx
    have h : x∉agreement A v ∧ x∉T := by simpa using no
    have a := mt mem_agreement.mpr h.1
    have b := mt (mem_agreement (v:=w) (x:=v+x) (A:=A)).mpr (mt (mem_shift (agreement A w) v x).mpr h.2)
    rw [show (v+w)+x=w+(v+x) from by ac_rfl] at fail
    tauto
  exact (card_le_card le).trans (by simpa [T] using card_union_le (agreement A v) T)

theorem two_rare {n m : ℕ} (A : Finset (Cube n)) (half : 2^n ≤ 2*A.card)
    {v w : Cube n} (first_bound : (representatives A v).card ≤ m) (second_bound : (representatives A w).card ≤ m) :
    (boundary A (v+w)).card ≤ 4*m := by
  have a := agreement_count A v
  have b := agreement_count A w
  have h := boundary_le_agreements A v w
  omega

end Green51AffinePopularity

#print axioms Green51AffinePopularity.agreement
#print axioms Green51AffinePopularity.boundary
#print axioms Green51AffinePopularity.mem_agreement
#print axioms Green51AffinePopularity.mem_boundary
#print axioms Green51AffinePopularity.mem_shift
#print axioms Green51AffinePopularity.agreement_count
#print axioms Green51AffinePopularity.boundary_le_agreements
#print axioms Green51AffinePopularity.two_rare
