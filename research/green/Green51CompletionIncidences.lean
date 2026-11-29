import Green51ElevenExtensionSums
import Green51SeventeenAffineExtensions

/-! # Counting eighteen-point completions by marking one fresh site -/

open Finset Green50Downsets Green51TenDimensions Green51SixteenSites Green51ElevenDeletions
open scoped Classical
namespace Green51CompletionNumbers
local notation "V" => Cube 11

/-- Eighteen-point avoiders containing the prescribed physical subset. -/
noncomputable def completions (A : Finset V) : Finset (Finset V) :=
  univ.filter (fun B => B.card=18 ∧ (¬∃p,FlatAt B p) ∧ A⊆B)

theorem mem_completions {A B : Finset V} :
    B∈completions A ↔ B.card=18 ∧ (¬∃p,FlatAt B p) ∧ A⊆B := by
  simp [completions]

private theorem count_flags {α : Type} [DecidableEq α] (sites : Finset α) (blocks : Finset (Finset α))
    (children : α → Finset (Finset α)) (n : ℕ) (inc : ∀x,children x=blocks.filter (fun B => x∈B))
    (fibre : ∀B∈blocks,(sites.filter (fun x => x∈B)).card=n) :
    n*blocks.card=∑x∈sites,(children x).card := by
  symm
  calc
    _ = ∑x∈sites,∑B∈blocks,if x∈B then 1 else 0 := by
      apply sum_congr rfl;intro x _
      rw [inc];simp only [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    _ = ∑B∈blocks,∑x∈sites,if x∈B then 1 else 0 := sum_comm
    _ = ∑ _∈blocks,n := by
      apply sum_congr rfl;intro B hb
      simpa only [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using fibre B hb
    _ = _ := by simp [Nat.mul_comm]

/-- Count a completion together with a marked new site in the two possible orders. -/
theorem count_next (A : Finset V) :
    (18-A.card)*(completions A).card=∑x∈extensions A,(completions (insert x A)).card := by
  have inc (x : V) : completions (insert x A)=(completions A).filter (fun B => x∈B) := by
    ext B;simp only [mem_filter,mem_completions,insert_subset_iff];tauto
  have fibre {B : Finset V} (hb : B∈completions A) :
      (extensions A).filter (fun x => x∈B)=B\A := by
    obtain ⟨_,safe,sub⟩ := mem_completions.mp hb
    ext x
    constructor
    · intro h;obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      exact mem_sdiff.mpr ⟨h₂,(mem_filter.mp h₁).2.1⟩
    · intro h;obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₂,fun ⟨p,f⟩ =>
        safe ⟨p,Green51FlatSections.flat_mono (insert_subset h₁ sub) f⟩⟩,h₁⟩
  apply count_flags (extensions A) (completions A) (fun x => completions (insert x A)) (18-A.card) inc
  intro B hb
  obtain ⟨size,_,sub⟩ := mem_completions.mp hb
  rw [fibre hb,card_sdiff_of_subset sub,size]

theorem eighteen {A : Finset V} (n : A.card=18) (safe : ¬∃p,FlatAt A p) :
    (completions A).card=1 := by
  apply card_eq_one.mpr
  refine ⟨A,?_⟩
  ext B
  rw [mem_completions,mem_singleton]
  constructor
  · rintro ⟨c,_,sub⟩;exact (eq_of_subset_of_card_le sub (by omega)).symm
  · rintro rfl;exact ⟨n,safe,Subset.rfl⟩

theorem seventeen {A : Finset V} (n : A.card=17) (safe : ¬∃p,FlatAt A p) :
    (completions A).card=12 := by
  have old := twelve n safe
  have same : good A=extensions A := by
    ext x;rw [good_iff n];simp [extensions]
  rw [same] at old
  have eq := count_next A
  have each (x : V) (hx : x∈extensions A) : (completions (insert x A)).card=1 := by
    obtain ⟨fresh,ok⟩ := (mem_filter.mp hx).2
    exact eighteen (by rw [card_insert_of_notMem fresh,n]) ok
  rw [sum_congr rfl each,n] at eq
  simpa [old] using eq

theorem sixteen {A : Finset V} (n : A.card=16) :
    (completions A).card=6*(extensions A).card := by
  have eq := count_next A
  have each (x : V) (hx : x∈extensions A) : (completions (insert x A)).card=12 := by
    obtain ⟨fresh,ok⟩ := (mem_filter.mp hx).2
    exact seventeen (by rw [card_insert_of_notMem fresh,n]) ok
  rw [sum_congr rfl each,n] at eq
  norm_num only [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.reduceSub] at eq
  omega

end Green51CompletionNumbers
#print axioms Green51CompletionNumbers.sixteen
