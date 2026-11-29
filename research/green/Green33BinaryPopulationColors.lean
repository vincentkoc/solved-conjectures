import Green33BinaryCosetCertificates

/-! A binary quotient of order two or four has exactly one exceptional
coset population when its squared discrepancy is as small as possible. -/
namespace Green33EvenOrderDefect
open Finset
open scoped Classical

theorem population_colors {I:Type} [Fintype I] [DecidableEq I] (d:I→ℕ) (k:ℕ) (u:Fin 2)
    (order:Fintype.card I=quotientCard u) (odd:k%2=1) (mass:(∑ i,d i)=k)
    (trace:quotientCard u*(∑ i,d i^2)+1=k^2+quotientCard u):
    let j:Fin 60:=⟨k%60,Nat.mod_lt _ (by decide)⟩
    ∃ a:I,∀ i, (quotientCard u:ℤ)*d i-k=if i=a then bias u j 0 else bias u j 1 := by
  let j:Fin 60:=⟨k%60,Nat.mod_lt _ (by decide)⟩
  let T:ℤ:=quotientCard u
  let z (i:I):ℤ:=T*d i-k
  have m:(∑ i,(d i:ℤ))=k:=by exact_mod_cast mass
  have t:T*(∑ i,(d i:ℤ)^2)+1=(k:ℤ)^2+T:=by dsimp only [T];exact_mod_cast trace
  have c:(Fintype.card I:ℤ)=T:=by dsimp only [T];exact_mod_cast order
  have cz:(∑ i,z i)=0:=by simp only [z,sum_sub_distrib,←mul_sum,m,sum_const,card_univ,nsmul_eq_mul,c];ring
  have expand (i:I):z i^2=T^2*(d i:ℤ)^2-(2*T*k)*(d i)+k^2:=by dsimp only [z];ring
  have squares:(∑ i,z i^2)=T*(T-1):=by
    simp_rw [expand];simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,m,sum_const,card_univ,nsmul_eq_mul,c]
    linear_combination T*t
  have val (i:I):z i=bias u j 0 ∨ z i=bias u j 1:=by
    have bd:=single_le_sum (s:=univ) (fun i _=>sq_nonneg (z i)) (mem_univ i)
    rw [squares] at bd
    have mod4:j.val%4=k%4:=by dsimp only [j];omega
    fin_cases u
    · change z i^2≤2*(2-1) at bd
      change z i=1 ∨ z i= -1
      have absB:-1≤z i ∧ z i≤1:=by constructor <;> by_contra! h <;> nlinarith only [bd,h]
      change 2*(d i:ℤ)-k=1 ∨ 2*(d i:ℤ)-k= -1
      change -1≤2*(d i:ℤ)-k ∧ 2*(d i:ℤ)-k≤1 at absB
      omega
    · change z i^2≤4*(4-1) at bd
      have absB:-3≤z i ∧ z i≤3:=by constructor <;> by_contra! h <;> nlinarith only [bd,h]
      change -3≤4*(d i:ℤ)-k ∧ 4*(d i:ℤ)-k≤3 at absB
      change 4*(d i:ℤ)-k=_ ∨ 4*(d i:ℤ)-k=_
      simp only [bias,rareBias,mod4]
      by_cases ph:k%4=1 <;> simp [ph] <;> omega
  let S:=univ.filter (fun i=>z i=bias u j 0)
  have each (i:I):z i=(if i∈S then bias u j 0-bias u j 1 else 0)+bias u j 1:=by
    have either:=val i
    by_cases h:i∈S
    · rw [if_pos h,(mem_filter.mp h).2];ring
    · rw [if_neg h,zero_add];exact either.resolve_left (fun eq=>h (mem_filter.mpr ⟨mem_univ _,eq⟩))
  have sumc:(S.card:ℤ)*(bias u j 0-bias u j 1)+T*bias u j 1=0:=by
    simp_rw [each] at cz
    simpa only [sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,nsmul_eq_mul,c] using cz
  have single:S.card=1:=by
    fin_cases u <;> simp [T,quotientCard,bias,rareBias] at sumc <;> (try split_ifs at sumc) <;> omega
  obtain ⟨a,ha⟩:=card_eq_one.mp single
  refine ⟨a,fun i=>?_⟩
  change z i=if i=a then bias u j 0 else bias u j 1
  rw [each,ha];by_cases h:i=a <;> simp [h]

#print axioms population_colors
end Green33EvenOrderDefect
