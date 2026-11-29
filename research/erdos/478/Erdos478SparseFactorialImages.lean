import Erdos478SeparatedPhaseInformation
import Erdos478CyclicShortReturn

/-! # A finite tail bound on the actual factorial images of index classes -/
namespace Erdos478.SpacedPhases
open Finset WeightedInformation
noncomputable section

def residues (p b h m z : ℕ) :=
  ((Ico b (b+h)).filter (fun n => n%m=z)).image (fun n => n.factorial%p)

/-- The image-size version has an exact integer bound and no entropy boundary factor. -/
theorem image_pair {p b h m a l : ℕ} (hp : p.Prime) (hm : 0<m) (ha : a<m)
    (hl : 0<l) (period : l≤m) (fit : b+h≤p) :
    h/m-1 ≤ l*(residues p b h m ((b+a)%m)).card*(residues p b h m ((b+a+l)%m)).card := by
  let J := progression (b+a) m (h/m-1)
  let A := residues p b h m ((b+a)%m)
  let B := residues p b h m ((b+a+l)%m)
  let f (n : ℕ) := (n.factorial%p,(n+l).factorial%p)
  have starts (n : ℕ) (hn : n∈J) : n∈part (Ico b (b+h)) (fun x => x%m) ((b+a)%m) := by
    simpa only [Nat.add_zero] using (period_hits (b:=b) (h:=h) (j:=0) ha (Nat.zero_le _) hn)
  have inside (n : ℕ) (hn : n∈J) : n<p :=
    (mem_Ico.mp (mem_filter.mp (starts n hn)).1).2.trans_le fit
  have maps (n : ℕ) (hn : n∈J) : f n∈A ×ˢ B :=
    mem_product.mpr ⟨mem_image_of_mem _ (starts n hn),mem_image_of_mem _ (period_hits ha period hn)⟩
  have bound : J.card≤(A ×ˢ B).card*l := by
    calc
      _ = ∑ t∈A ×ˢ B,(J.filter fun n => f n=t).card := (card_eq_sum_card_fiberwise maps)
      _ ≤ ∑ _t∈A ×ˢ B,l := by
        apply sum_le_sum
        rintro ⟨a,c⟩ _
        simpa only [f,Prod.mk.injEq] using endpoint_fibre hp hl J inside a c
      _ = _ := by simp
  rw [card_product,show J.card=h/m-1 from progression_card _ _ hm] at bound
  change h/m-1≤l*A.card*B.card
  simpa only [Nat.mul_assoc,Nat.mul_comm l] using bound

/-- The bound applies to every nonnegative integer cap and counts entire classes. -/
theorem small_image_count {p b h m : ℕ} (hp : p.Prime) (hm : 0<m) (fit : b+h≤p) (M : ℕ) :
    let S := (range m).filter fun a => (residues p b h m ((b+a)%m)).card≤M
    S.card*(h/m-1)≤m*M^2 := by
  let S := (range m).filter fun a => (residues p b h m ((b+a)%m)).card≤M
  change S.card*(h/m-1)≤m*M^2
  rcases S.eq_empty_or_nonempty with e|hne
  · simp [e]
  obtain ⟨a,ha,l,hl,hper,havg,ret⟩ := short_return hm S (filter_subset ..) hne
  obtain ⟨hr,first⟩ := mem_filter.mp ha
  have last := (mem_filter.mp ret).2
  change (residues p b h m ((b+((a+l)%m))%m)).card≤M at last
  rw [Nat.add_mod_mod,←Nat.add_assoc] at last
  have bound := (image_pair hp hm (mem_range.mp hr) hl hper fit).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left l first) last)
  calc
    _ ≤ S.card*(l*M*M) := Nat.mul_le_mul_left S.card bound
    _ = (l*S.card)*M^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ havg

#print axioms image_pair
#print axioms small_image_count
end
end Erdos478.SpacedPhases
