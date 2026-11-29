import HosoyaRoughNeighborRankProjection

/-! Residue exclusions for many dilates of a single return index. -/
namespace Arxiv.«2211.10788».RoughMultiples
open Finset NeighborRoughGaps CongruenceClosure

noncomputable def upperClasses (z Y B M q : ℕ) : Finset (ZMod q) := by
  classical exact (rankCandidates z Y B q).image (fun p => (firstHit M p:ZMod q))

noncomputable def signedClasses (z Y B M q : ℕ) : Finset (ZMod q) := by
  classical
  let U := upperClasses z Y B M q
  exact U ∪ U.image (fun x => -x)

noncomputable def dilateClasses (z Y B M H q : ℕ) : Finset (ZMod q) := by
  classical exact (Icc 1 H).biUnion fun k => (signedClasses z Y B M q).image (fun x => (k:ZMod q)⁻¹*x)

theorem dilate_card (z Y B M H q : ℕ) : (dilateClasses z Y B M H q).card ≤
    2*H*(rankCandidates z Y B q).card := by
  classical
  let U := upperClasses z Y B M q
  have ub : U.card≤(rankCandidates z Y B q).card := card_image_le
  have sb : (signedClasses z Y B M q).card≤2*(rankCandidates z Y B q).card :=
    (card_union_le ..).trans (by linarith only [ub,show (U.image (fun x => -x)).card≤U.card from card_image_le])
  calc _ ≤ ∑ k∈Icc 1 H,((signedClasses z Y B M q).image (fun x => (k:ZMod q)⁻¹*x)).card :=
              card_biUnion_le
       _ ≤ ∑ _k∈Icc 1 H,2*(rankCandidates z Y B q).card := sum_le_sum fun _ _ => card_image_le.trans sb
       _ = _ := by simp;ring

private theorem upper {z Y Y₀ B T p t : ℕ} [Fact p.Prime] (small : p<Y) (cap : Y≤Y₀)
    (six : 6≤T) (level : z<T) (hit : p∣lucasFibonacciSum (returnStep Y₀ T*t)) :
    ∃ q∈rankPrimes T Y, q∣fibonacciStepRank p 1 ∧
      (t:ZMod q)∈upperClasses z Y B (returnStep Y₀ T) q := by
  classical
  let M := returnStep Y₀ T
  let r := fibonacciStepRank p 1
  obtain ⟨q,mq,qr,_⟩ := upper_rank_projection (z:=z) (small.trans_le cap) six level hit
  obtain ⟨iq,qp⟩ := mem_filter.mp mq
  have tq := (mem_Ioc.mp iq).1
  have : Fact q.Prime := ⟨qp⟩
  have hr : 0<r := (IndexDivisors.rank_properties p 1).1
  have rle : r≤p+1 := IndexDivisors.rank_le_prime_add_one 1
  have qle := Nat.le_of_dvd hr qr
  have pr : p.Prime := Fact.out
  have ht : p∣lucasFibonacciSum (0+1*(M*t)) := by simpa [M] using hit
  have cls (u : ℕ) : p∣lucasFibonacciSum u ↔ u ≡ M*t [MOD r] := by
    simpa using upper_divisor_parameter_class ht u
  have per := upper_quadratic_field_period pr (by omega : 5<p) (M*t)
  have he := (cls (M*t+(p*p-1))).mp ((per.dvd_iff (dvd_refl p)).mpr hit)
  have dq : q∣p*p-1 := qr.trans (Nat.modEq_zero_iff_dvd.mp
    (Nat.ModEq.add_left_cancel' (M*t) (by simpa using he)))
  have split : (p-1)*(p+1)=p*p-1 := by
    have hp := pr.one_le
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one];omega
  rw [←split] at dq
  have cp : p∈rankCandidates z Y B q :=
    mem_shifted_candidates qp.pos (by omega) (by omega : Y/q<Y/q+B+1) pr small (qp.dvd_mul.mp dq)
  have ex : ∃ u, p∣lucasFibonacciSum (M*u) := ⟨t,hit⟩
  have seed : p∣lucasFibonacciSum (M*firstHit M p) := by
    simp only [firstHit,dif_pos ex];exact Nat.find_spec ex
  have eq := (ZMod.natCast_eq_natCast_iff ..).mpr (((cls _).mp seed).of_dvd qr)
  push_cast at eq
  have nz : (M:ZMod q)≠0 := (ZMod.natCast_eq_zero_iff ..).not.mpr
    (prime_not_dvd_return_step qp tq (by omega))
  exact ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨tq,by omega⟩,qp⟩,qr,
    mem_image.mpr ⟨p,cp,mul_left_cancel₀ nz eq⟩⟩

private theorem negative {z Y Y₀ B T p t : ℕ} [Fact p.Prime] (small : p<Y) (cap : Y≤Y₀)
    (six : 6≤T) (level : z<T)
    (hit : (signed (-(↑(returnStep Y₀ T*t:ℕ):ℤ)):ZMod p)=0) :
    ∃ q∈rankPrimes T Y, -(t:ZMod q)∈upperClasses z Y B (returnStep Y₀ T) q := by
  let M := returnStep Y₀ T
  let r := fibonacciStepRank p 1
  have hr : 0<r := (IndexDivisors.rank_properties p 1).1
  obtain ⟨L,Lp,fix⟩ := signed_forward_period p (-(↑(M*t:ℕ):ℤ))
  let u := t*(L*r)-t
  have hu : u+t=t*(L*r) := Nat.sub_add_cancel (Nat.le_mul_of_pos_right t (Nat.mul_pos Lp hr))
  have ui : (u:ℤ)+t=(t:ℤ)*(L*r) := by exact_mod_cast hu
  have cl : (↑(M*u:ℕ):ℤ) ≡ -(↑(M*t:ℕ):ℤ) [ZMOD (L:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-((M:ℤ)*t*r),?_⟩
    push_cast
    linear_combination -((M:ℤ)*ui)
  have trans := fix (↑(M*u:ℕ):ℤ) (by omega) cl
  rw [signed_nat] at trans
  have natHit : p∣lucasFibonacciSum (M*u) :=
    (ZMod.natCast_eq_zero_iff ..).mp (by simpa only [Int.cast_natCast] using trans.trans hit)
  obtain ⟨q,mem,qr,res⟩ := upper (B:=B) small cap six level natHit
  have eq := congrArg (fun a : ℕ => (a:ZMod q)) hu
  push_cast at eq
  rw [(ZMod.natCast_eq_zero_iff ..).mpr qr,mul_zero,mul_zero] at eq
  exact ⟨q,mem,(eq_neg_of_add_eq_zero_left eq) ▸ res⟩

/-- A hit at any of the first H dilates forces an excluded class of the original parameter. -/
theorem project_dilate {z Y Y₀ B T p H k t m : ℕ} [Fact p.Prime] (small : p<Y) (cap : Y≤Y₀)
    (six : 6≤T) (level : z<T) (kp : 0<k) (kh : k≤H) (hT : H≤T)
    (idx : returnStep Y₀ T*(k*t)=m+2)
    (hit : p∣lucasFibonacciSum (m+2) ∨ p∣lowerNeighborAtAddTwo m) :
    ∃ q∈rankPrimes T Y, (t:ZMod q)∈dilateClasses z Y B (returnStep Y₀ T) H q := by
  classical
  let M := returnStep Y₀ T
  have pair : ∃ q∈rankPrimes T Y, (↑(k*t:ℕ):ZMod q)∈signedClasses z Y B M q := by
    rcases hit with h|h
    · obtain ⟨q,mem,_,bad⟩ := upper (B:=B) small cap six level (idx ▸ h)
      exact ⟨q,mem,mem_union_left _ bad⟩
    · have negHit : (signed (-(↑(M*(k*t):ℕ):ℤ)):ZMod p)=0 := by
        rw [show M*(k*t)=m+2 from idx,signed_lower]
        push_cast
        rw [(ZMod.natCast_eq_zero_iff ..).mpr h,mul_zero]
      obtain ⟨q,mem,bad⟩ := negative (B:=B) small cap six level negHit
      exact ⟨q,mem,mem_union_right _ (mem_image.mpr ⟨_,bad,neg_neg _⟩)⟩
  obtain ⟨q,mem,bad⟩ := pair
  have info := mem_filter.mp mem
  have : Fact q.Prime := ⟨info.2⟩
  have kq : k<q := lt_of_le_of_lt (kh.trans hT) (mem_Ioc.mp info.1).1
  have nz : (k:ZMod q)≠0 := (ZMod.natCast_eq_zero_iff ..).not.mpr (Nat.not_dvd_of_pos_of_lt kp kq)
  refine ⟨q,mem,mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨kp,kh⟩,mem_image.mpr ⟨_,bad,?_⟩⟩⟩
  push_cast
  rw [←mul_assoc,inv_mul_cancel₀ nz,one_mul]

#print axioms dilate_card
#print axioms project_dilate
end Arxiv.«2211.10788».RoughMultiples
