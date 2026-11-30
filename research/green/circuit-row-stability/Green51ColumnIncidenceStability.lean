import Green51PrivateColumnProbabilities

/-! # Private output coordinates of a binary map expanding Hamming weight -/

open scoped Pointwise

open Finset Green51CircuitMatching Green39WeightedSubsetAverage
open scoped BigOperators Classical
namespace Green51RowPacking

variable {I V : Type*} [DecidableEq I] [DecidableEq V]

def privateColumns (S : I → Finset V) (T : Finset I) (Z : Finset V) := Z.filter (fun v => (incident S T v).card=1)

theorem nonprivate_bound (S : I → Finset V) (T : Finset I) (Z : Finset V) (r : ℕ)
    (sub : ∀ i∈T,S i⊆Z) (gain : ∀ P⊆T,r*P.card≤(bits S P).card) :
    (Z\privateColumns S T Z).card+r*T.card*4≤4*Z.card := by
  classical
  let U := privateColumns S T Z
  let B := Z\U
  have uz : U⊆Z := filter_subset _ _
  have row (P : Finset I) (pt : P⊆T) : ((bits S P).card:ℝ)=∑ v∈Z,hit S v P := by
    have inc := (bits_subset S P).trans (biUnion_subset.mpr fun i h => sub i (pt h))
    simp [hit,inter_eq_right.mpr inc]
  have low := avg_mono (p:=(3/4:ℝ)) (q:=1/4) (by norm_num) (by norm_num) T
    (f:=fun P => (r:ℝ)*P.card) (g:=fun P => ((bits S P).card:ℝ)) (fun P p => by exact_mod_cast gain P p)
  change mean T (fun P => (r:ℝ)*P.card) ≤ mean T (fun P => ((bits S P).card:ℝ)) at low
  have scale := mean_linear T (r:ℝ) 0 (fun P => (P.card:ℝ)) (fun _ => 0)
  simp only [zero_mul,add_zero,mean_size] at scale
  rw [scale,mean_congr T row,mean_sums] at low
  have split := sum_sdiff uz (f:=fun v => mean T (hit S v))
  have solo : (∑ v∈U,mean T (hit S v))=(U.card:ℝ)*(3/4) := by
    have val (v : V) (hv : v∈U) : mean T (hit S v)=3/4 := private_probability S T v (mem_filter.mp hv).2
    rw [sum_congr rfl val]
    simp
  have cap : (∑ v∈B,mean T (hit S v))≤(B.card:ℝ)*(9/16) := by
    calc _ ≤ ∑ _v∈B,(9/16:ℝ) := sum_le_sum (fun v hv => other_probability S T v (fun one =>
                          (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,one⟩)))
         _ = _ := by simp
  have size := card_sdiff_add_card_eq_card uz
  change B.card+U.card=Z.card at size
  have realSize : (B.card:ℝ)+U.card=Z.card := by exact_mod_cast size
  rw [←split,solo] at low
  have realBound : (B.card:ℝ)+(r:ℝ)*T.card*4≤4*(Z.card:ℝ) := by nlinarith only [low,cap,realSize]
  exact_mod_cast realBound

theorem deficient_rows (S : I → Finset V) (T : Finset I) (Z : Finset V) (r : ℕ)
    (sub : ∀ i∈T,S i⊆Z) (gain : ∀ P⊆T,r*P.card≤(bits S P).card) :
    (T.filter (fun i => (S i∩privateColumns S T Z).card<r)).card≤4*(Z.card-r*T.card) := by
  classical
  let U := privateColumns S T Z
  let B := T.filter (fun i => (S i∩U).card<r)
  have bt : B⊆T := filter_subset _ _
  have pay := gain B bt
  have inc := (bits_subset S B).trans (biUnion_subset.mpr fun i h => sub i (bt h))
  have lost : (bits S B\U).card≤(Z\U).card := card_le_card (fun x hx => mem_sdiff.mpr ⟨inc (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩)
  have rest : bits S B∩U⊆B.biUnion (fun i => S i∩U) := by
    intro v h
    obtain ⟨i,it,hit⟩ := mem_biUnion.mp (bits_subset S B (mem_inter.mp h).1)
    exact mem_biUnion.mpr ⟨i,it,mem_inter.mpr ⟨hit,(mem_inter.mp h).2⟩⟩
  have low := (card_le_card rest).trans (card_biUnion_le ..)
  have sum := sum_le_sum (s:=B) (fun i hi => Nat.succ_le_of_lt ((mem_filter.mp hi).2) :
    ∀ i∈B,(S i∩U).card+1≤r)
  simp only [Nat.succ_eq_add_one,sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_one] at sum
  have eq := card_sdiff_add_card_inter (bits S B) U
  have upper := nonprivate_bound S T Z r sub gain
  change (Z\U).card+r*T.card*4≤4*Z.card at upper
  change B.card≤_
  calc B.card ≤ (Z\U).card := by nlinarith only [pay,lost,low,sum,eq]
       _ ≤ 4*(Z.card-r*T.card) := by omega

end Green51RowPacking

#print axioms Green51RowPacking.nonprivate_bound
#print axioms Green51RowPacking.deficient_rows
