import Green33TilingUnitSieve

/-! A one-sided discrepancy costs only half the powerset in the
inclusion-exclusion estimate over the prime-divisor kernels. -/
namespace Green33ParityVariance
open Finset Green33TilingObstruction Green33TotientObstruction
open scoped Classical

theorem weighted_unit_deficit (N:ℕ) [NeZero N] (large:1<N) (w:ZMod N→ℤ) (C L:ℤ)
    (missing:∀ x:ZMod N,IsUnit x → w x= -L)
    (cuts:∀ d:ℕ,(div:d∣N) →
      let J:Finset (ZMod N):=univ.filter (fun x=>residue div x=0)
      0≤∑ x∈J,w x ∧ (∑ x∈J,w x)≤C) :
    2*(N.totient:ℤ)*L≤(2:ℤ)^N.primeFactors.card*C := by
  obtain ⟨P,free,card,system⟩:=unit_kernel_system N
  let S:=N.primeFactors
  let U:=S.inf (fun p=>(P p)ᶜ)
  let h (D:Finset ℕ):ℤ:=∑ x∈D.inf P,w x
  let sign (D:Finset ℕ):ℤ:=(-1:ℤ)^D.card
  have bounds (D:Finset ℕ) (hd:D∈S.powerset):0≤h D ∧ h D≤C:=by
    obtain ⟨d,_,div,same⟩:=system D hd
    have e:D.inf P=univ.filter (fun x:ZMod N=>residue div x=0):=by ext x;simp [same]
    simpa only [h,e] using cuts d div
  have sumU:(∑ x∈U,w x)= -(N.totient:ℤ)*L:=by
    have e:(∑ x∈U,w x)=∑ _x∈U,(-L):=sum_congr rfl (fun x hx=>missing x ((free x).mp hx))
    rw [e,sum_const,nsmul_eq_mul,show U.card=N.totient from card];ring
  have incl:=inclusion_exclusion_sum_inf_compl S P w
  change ∑ x∈U,w x=∑ D∈S.powerset,sign D • h D at incl
  simp only [zsmul_eq_mul,Int.cast_id,sumU] at incl
  have pos:0<S.card:=card_pos.mpr (Nat.nonempty_primeFactors.mpr large)
  have zero:(∑ D∈S.powerset,sign D)=0:=by
    have e:=prod_add (fun _p:ℕ=>(-1:ℤ)) (fun _p:ℕ=>(1:ℤ)) S
    simpa [sign,zero_pow pos.ne'] using e.symm
  have bound (D:Finset ℕ) (hd:D∈S.powerset) : -(sign D*(2*h D-C))≤C:=by
    obtain ⟨lo,hi⟩:=bounds D hd
    have mag:|sign D|=1:=by simp [sign,abs_pow]
    rcases abs_eq (by decide : (0:ℤ)≤1) |>.mp mag with a|b
    · rw [a];linarith
    rw [b];linarith
  have total:=sum_le_sum bound
  have eq:(∑ D∈S.powerset,-(sign D*(2*h D-C)))=
      -2*(∑ D∈S.powerset,sign D*h D)+(∑ D∈S.powerset,sign D)*C:=by
    rw [mul_sum,sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro D _;ring
  rw [eq,zero,zero_mul,add_zero,sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at total
  linarith only [incl,total]

#print axioms weighted_unit_deficit
end Green33ParityVariance
