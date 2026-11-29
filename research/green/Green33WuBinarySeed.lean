import Green33SyndromeBits
import Green33BinaryRainbowSpread

/-! Wu's fifty parity-check columns and the ten classes of Davydov,
Marcugini, Pambianco and Wu, Theorem 5.2 (arXiv:2609.16078).
The zero vector gets its own class. -/

open Finset
open scoped Classical

namespace Green33BinaryDirections.Wu

private def table : List (ℕ × Fin 11) := [
  (2,0),(128,0),(202,0),(212,0),(771,0),(855,0),(897,0),(981,0),
  (86,1),
  (381,2),(893,2),(1003,2),
  (183,3),(297,3),
  (1,4),(65,4),(247,4),(256,4),(320,4),(438,4),(502,4),(734,4),
  (15,5),(173,5),(329,5),(366,5),(460,5),(559,5),(653,5),(846,5),
  (4,6),(16,6),(391,6),(491,6),(742,6),(754,6),(869,6),(881,6),
  (479,7),(1004,7),
  (403,8),
  (32,9),(341,9),(373,9),(576,9),(608,9),(777,9),(789,9),(821,9),(927,9),
  (0,10)]

private def entries := table.map Prod.fst

private def tag (a : ℕ) : Fin 11 := ((table.find? (fun z => z.1==a)).map Prod.snd).getD 0

private def sums := entries.flatMap (fun a =>
  (entries.filter (fun b => decide (tag a≠tag b))).map (fun b => a ^^^ b))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem mask : 1 ||| bitMask sums=2^1024-1 := by decide +kernel

private theorem all_small : ∀ a∈entries,a<1024 := by decide +kernel

private theorem witnesses {h : ℕ} (lo : h≠0) (hi : h<1024) :
    ∃ a∈entries,∃ b∈entries,tag a≠tag b ∧ a ^^^ b=h := by
  have bit := congrArg (fun x : ℕ => x.testBit h) mask
  have bit1 : (1:ℕ).testBit h=false := Nat.testBit_lt_two_pow
    (show 1<2^h by exact Nat.one_lt_two_pow lo)
  simp only [Nat.testBit_or,bit1,Bool.false_or,Nat.testBit_two_pow_sub_one,decide_eq_true hi] at bit
  obtain ⟨a,ha,z⟩ := List.mem_flatMap.mp ((bitMask_test sums h).mp bit)
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp z
  have sub := List.mem_filter.mp hb
  exact ⟨a,ha,b,sub.1,of_decide_eq_true sub.2,eq⟩

private def labels : Finset (Fin 1024) := univ.filter (fun a => a.val∈entries)
private theorem labels_size : labels.card=51 := by decide +kernel

private noncomputable def readWord : Fin 1024 ≃ Cube 10 :=
  Equiv.ofBijective _ (word_bijective 10)

noncomputable def seed := labels.map readWord.toEmbedding
noncomputable def color (z : Cube 10) : Fin 11 := tag (readWord.symm z).val

theorem seed_size : seed.card=51 := (card_map ..).trans labels_size

theorem complete : Rainbow seed color := by
  classical
  intro z nz
  let h := readWord.symm z
  have eq : word 10 h.val=z := readWord.apply_symm_apply z
  have lo : h.val≠0 := fun zero => nz (by rw [←eq,zero,word_zero])
  obtain ⟨a,ha,b,hb,diff,hs⟩ := witnesses lo h.isLt
  let u : Fin 1024 := ⟨a,all_small a ha⟩
  let v : Fin 1024 := ⟨b,all_small b hb⟩
  have inside (x : Fin 1024) (hx : x.val∈entries) : readWord x∈seed :=
    mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  refine ⟨_,inside u ha,_,inside v hb,?_,?_⟩
  · simpa only [color,Equiv.symm_apply_apply] using diff
  · change word 10 a+word 10 b=z
    rw [← word_xor,hs,eq]

end Green33BinaryDirections.Wu

#print axioms Green33BinaryDirections.Wu.seed_size
#print axioms Green33BinaryDirections.Wu.complete
