import CurlingPrefixCompression

/-! Count the exceptional finite-alphabet seeds by the lengths of their decoding blocks. -/

set_option pp.fullNames true

namespace Arxiv.«0912.2382».PrefixLaws

open Finset

def words (A : Finset ℤ) : ℕ → Finset (List ℤ)
  | 0 => {[]}
  | n+1 => (A ×ˢ words A n).image fun pair => pair.1 :: pair.2

theorem words_card (A : Finset ℤ) (n : ℕ) : (words A n).card = A.card^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have inj : Function.Injective (fun pair : ℤ × List ℤ => pair.1 :: pair.2) := by
      rintro ⟨a,L⟩ ⟨b,K⟩ eq
      simpa using eq
    rw [words,card_image_of_injective _ inj,card_product,ih,pow_succ,Nat.mul_comm]

theorem mem_words {A : Finset ℤ} {n : ℕ} {W : List ℤ} :
    W ∈ words A n ↔ W.length = n ∧ ∀ x ∈ W, x ∈ A := by
  induction n generalizing W with
  | zero => cases W <;> simp [words]
  | succ n ih =>
    cases W with
    | nil => simp [words]
    | cons a L =>
      simp [words,ih,List.mem_cons,or_imp,forall_and,and_left_comm]

noncomputable def vulnerable (A : Finset ℤ) (N T : ℕ) : Finset (List ℤ) := by
  classical exact (words A N).filter fun W => ∃ a L, W = a::L ∧ ¬agree T a L

theorem vulnerable_bound {A : Finset ℤ} {N T : ℕ} (hn : 2 ≤ N) (ht : T ≤ N) :
    (vulnerable A N T).card ≤ ∑ d ∈ range ((N+T)/2+1), A.card^d := by
  classical
  let decode (Y : List ℤ) := ((List.replicate N Y).flatten).take N
  let fiber (d : ℕ) := (words A d).image decode
  have incl : vulnerable A N T ⊆ (range ((N+T)/2+1)).biUnion fiber := by
    intro W hW
    obtain ⟨word,a,L,rfl,bad⟩ := mem_filter.mp hW
    obtain ⟨len,alphabet⟩ := mem_words.mp word
    have non : L ≠ [] := by rintro rfl; simp at len; omega
    obtain ⟨Y,_,sub,size,enc⟩ := compressed_seed non (by omega) bad
    rw [len] at size enc
    have block : Y ∈ words A Y.length := mem_words.mpr ⟨rfl,fun x h => alphabet x (sub.subset h)⟩
    exact mem_biUnion.mpr ⟨Y.length,mem_range.mpr (by omega),mem_image.mpr ⟨Y,block,enc.symm⟩⟩
  calc
    _ ≤ _ := card_le_card incl
    _ ≤ ∑ d ∈ range ((N+T)/2+1), (fiber d).card := card_biUnion_le
    _ ≤ _ := sum_le_sum (fun d _ => (card_image_le.trans (words_card A d).le))

#print axioms Arxiv.«0912.2382».PrefixLaws.words_card
#print axioms Arxiv.«0912.2382».PrefixLaws.mem_words
#print axioms Arxiv.«0912.2382».PrefixLaws.vulnerable_bound

end Arxiv.«0912.2382».PrefixLaws
