import Green51TypicalGraphDimensions
import Green51SparseDimensionLimit

/-! # Exact square-root inputs at every fixed density below the graph limit -/

open scoped Pointwise

open Filter Finset Green53BasisHoles Green51SparseFlatMatchings
open scoped Classical Topology Pointwise
namespace Green51TypicalGraphDoubles
local notation "F" => ZMod 2

theorem square_existence {a : ℝ} (ha : a<1-Real.exp (-(1/2:ℝ))) : ∀ᶠ m : ℕ in atTop,
    ∃ A : Finset (Cube (2*m)), A.card=2^m ∧ a*(2:ℝ)^(2*m)≤(A+A).card ∧
      maxCosetDim F (Cube (2*m)) (↑(A+A):Set _)≤cut_dim (2*m)+1 := by
  classical
  let E := fun m : ℕ => chart (2*m) m m (by omega)
  let δ : ℝ := 1-Real.exp (-(1/2:ℝ))-a
  have dp : 0<δ := sub_pos.mpr ha
  filter_upwards [(joint_typical E dp).eventually_lt_const (by norm_num : (0:ℝ)<1)] with m small
  let B := bad_graphs m (E m).toEquiv δ
  have nfull : B≠univ := by
    intro eq
    change fraction B<1 at small
    rw [eq,fraction,card_univ,Fintype.card_fun,Nat.cast_pow,div_self (by positivity)] at small
    exact lt_irrefl _ small
  have omitted : ∃ f, f∉B := by by_contra! h;exact nfull (eq_univ_of_forall h)
  obtain ⟨f,out⟩ := omitted
  have hf : ¬(δ≤|density (E m).toEquiv f-(1-Real.exp (-(1/2:ℝ)))| ∨
      graph_dim (E m).toEquiv f<Nat.log 2 (2*m)-3 ∨ cut_dim (2*m)+1<graph_dim (E m).toEquiv f) := by
    simpa [B,bad_graphs] using out
  let A := sample (E m).toEquiv f
  have c : Fintype.card (Cube m)=2^m := by simp [Cube,Fintype.card_pi]
  refine ⟨A,(sample_card ..).trans c,?_,le_of_not_gt (fun h => hf (Or.inr (Or.inr h)))⟩
  have near := lt_of_not_ge (fun h => hf (Or.inl h))
  have dpos := (abs_lt.mp near).1
  have more : a<density (E m).toEquiv f := by
    change -(1-Real.exp (-(1/2:ℝ))-a)<density (E m).toEquiv f-(1-Real.exp (-(1/2:ℝ))) at dpos
    linarith
  rw [density,c,Nat.cast_pow,Nat.cast_ofNat,lt_div_iff₀ (by positivity)] at more
  rw [show (2:ℝ)^(2*m)=2^m*2^m by rw [←pow_add];congr 1;omega]
  exact more.le

theorem all_dimensions {a : ℝ} (ha : a<1-Real.exp (-(1/2:ℝ))) : ∀ᶠ n : ℕ in atTop,
    ∃ A : Finset (Cube n), A.card=2^((n+1)/2) ∧ a*(2:ℝ)^n≤(A+A).card ∧
      maxCosetDim F (Cube n) (↑(A+A):Set _)≤cut_dim n+2 := by
  have half : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  filter_upwards [half.eventually (square_existence ha)] with n hh
  let d := 2*(n/2)
  let l := n-d
  have eq : d+l=n := by dsimp [d,l];omega
  have small : l≤1 := by dsimp [l,d];omega
  obtain ⟨A,sz,mass,rank⟩ := hh
  obtain ⟨C,szC,massC,rankC⟩ := Green51SidonThinning.full_lift l A
  have he : n/2+l=(n+1)/2 := by dsimp [d,l];omega
  have cardC : C.card=2^((n+1)/2) := by rw [szC,sz,←pow_add,he]
  have denC : a*(2:ℝ)^(d+l)≤(C+C).card := by
    rw [massC,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,←mul_assoc]
    exact mul_le_mul_of_nonneg_right mass (by positivity)
  have dimC : maxCosetDim F (Cube (d+l)) (↑(C+C):Set _)≤cut_dim n+2 := by
    have cap := cut_mono (by omega : d≤n)
    change _≤cut_dim d+1 at rank
    exact rankC.trans (Nat.add_le_add (rank.trans (Nat.add_le_add_right cap 1)) small |>.trans_eq (by omega))
  have witness : ∃ B : Finset (Cube (d+l)), B.card=2^((d+l+1)/2) ∧ a*(2:ℝ)^(d+l)≤(B+B).card ∧
      maxCosetDim F (Cube (d+l)) (↑(B+B):Set _)≤cut_dim (d+l)+2 :=
    ⟨C,cardC.trans (congrArg (fun i : ℕ => 2^((i+1)/2)) eq.symm),denC,dimC.trans_eq (congrArg (fun i => cut_dim i+2) eq.symm)⟩
  exact eq ▸ witness

theorem two_bit_sandwich : ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, 2≤b →
    Nat.log 2 n-(Nat.log 2 (b+2)+1)≤least_dimension n b ∧ least_dimension n b≤cut_dim n+2 := by
  have threshold : (1/4:ℝ)<1-Real.exp (-(1/2:ℝ)) := lt_trans (by norm_num) third_below_limit
  filter_upwards [all_dimensions threshold] with n witness b hb
  obtain ⟨A,sz,mass,cap⟩ := witness
  have least : 2^n ≤ 4*(A+A).card := by
    have eq : (2:ℝ)^n≤4*((A+A).card:ℝ) := by linarith
    exact_mod_cast eq
  have enough := least.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) hb))
  let R := {r : ℕ | ∃ B : Finset (Cube n), B.card=2^((n+1)/2) ∧ 2^n≤2^b*(B+B).card ∧ maxCosetDim F (Cube n) (↑(B+B):Set _) = r}
  have useA : maxCosetDim F (Cube n) (↑(A+A):Set _)∈R := ⟨A,sz,enough,rfl⟩
  obtain ⟨B,_,hB,eq⟩ := Nat.sInf_mem (show R.Nonempty from ⟨_,useA⟩)
  exact ⟨(all_dense_lower _ hB).trans_eq eq,(Nat.sInf_le useA).trans cap⟩

theorem two_bit_rate (b : ℕ → ℕ) (enough : ∀ᶠ n in atTop, 2≤b n)
    (sublog : Tendsto (fun n : ℕ => ((Nat.log 2 (b n+2)+1 : ℕ):ℝ)/(Nat.log 2 n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (least_dimension n (b n):ℝ)/(Nat.log 2 n:ℝ)) atTop (𝓝 1) := by
  have low : Tendsto (fun n : ℕ => 1-((Nat.log 2 (b n+2)+1 : ℕ):ℝ)/(Nat.log 2 n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub sublog
  have high : Tendsto (fun n : ℕ => 1+(4*(Nat.log 2 (Nat.log 2 n+1):ℝ)+36)/(Nat.log 2 n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add Green51BirthdayFlatBound.secondary_ratio
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [two_bit_sandwich,enough,Green51BirthdayFlatBound.log_grows.eventually_ge_atTop 1] with n sand hb pos
    have amt : Nat.log 2 n≤least_dimension n (b n)+(Nat.log 2 (b n+2)+1) := by have h := (sand _ hb).1;omega
    have real : (Nat.log 2 n:ℝ) ≤ (least_dimension n (b n):ℝ)+((Nat.log 2 (b n+2)+1:ℕ):ℝ) := by exact_mod_cast amt
    have hp : 0 < (Nat.log 2 n:ℝ) := by exact_mod_cast (by omega : 0 < Nat.log 2 n)
    field_simp [hp.ne'];linarith
  · filter_upwards [two_bit_sandwich,enough,Green51BirthdayFlatBound.log_grows.eventually_ge_atTop 1] with n sand hb pos
    have cap := (sand _ hb).2
    have real : (least_dimension n (b n):ℝ) ≤ (Nat.log 2 n:ℝ)+(Nat.log 2 (Nat.log 2 n+1):ℝ)+7+2 := by unfold cut_dim at cap;exact_mod_cast cap
    have hp : 0 < (Nat.log 2 n:ℝ) := by exact_mod_cast (by omega : 0 < Nat.log 2 n)
    field_simp [hp.ne'];linarith [show 0 ≤ (Nat.log 2 (Nat.log 2 n+1):ℝ) by positivity]

theorem same_sample (E : ∀ m : ℕ, Cube (2*m) ≃+ Cube m×Cube m) {ε : ℝ} (he : 0<ε) :
    Tendsto (fun m => fraction (univ.filter fun f : Cube m → Cube m =>
      ε≤|density (E m).toEquiv f-(1-Real.exp (-(1/2:ℝ)))| ∨
      ε≤|(graph_dim (E m).toEquiv f:ℝ)/(Nat.log 2 (2*m):ℝ)-1|)) atTop (𝓝 0) := by
  classical
  have grow : Tendsto (fun m : ℕ => 2*m) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k] with m hm
    omega
  have small := (Green51BirthdayFlatBound.secondary_ratio.comp grow).eventually_lt_const he
  have high := joint_typical E he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds high
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  · filter_upwards [small,(Green51BirthdayFlatBound.log_grows.comp grow).eventually_ge_atTop 1] with m ratio pos
    let L := Nat.log 2 (2*m)
    let J := Nat.log 2 (L+1)
    have lp : 0<(L:ℝ) := by exact_mod_cast (pos : 1≤L)
    change (4*(J:ℝ)+36)/(L:ℝ)<ε at ratio
    have er := (div_lt_iff₀ lp).mp ratio
    apply fraction_mono
    intro f hf
    by_contra out
    have good : |density (E m).toEquiv f-(1-Real.exp (-(1/2:ℝ)))|<ε ∧
        L-3≤graph_dim (E m).toEquiv f ∧ graph_dim (E m).toEquiv f≤L+J+8 := by
      have h := (show f∉bad_graphs m (E m).toEquiv ε from out)
      simpa only [bad_graphs,mem_filter,mem_univ,true_and,not_or,not_le,not_lt,cut_dim,
        Nat.add_assoc] using h
    have lo : L≤graph_dim (E m).toEquiv f+3 := by omega
    have lo' : (L:ℝ) ≤ (graph_dim (E m).toEquiv f:ℝ)+3 := by exact_mod_cast lo
    have hi : (graph_dim (E m).toEquiv f:ℝ)≤(L:ℝ)+(J:ℝ)+8 := by exact_mod_cast good.2.2
    rcases (mem_filter.mp hf).2 with far|far
    · exact (not_lt_of_ge far) good.1
    · apply (not_lt_of_ge far)
      change |(graph_dim (E m).toEquiv f:ℝ)/(L:ℝ)-1|<ε
      rw [abs_lt]
      constructor
      · rw [lt_sub_iff_add_lt',lt_div_iff₀ lp]
        nlinarith [show 0≤(J:ℝ) by positivity]
      · rw [sub_lt_iff_lt_add,div_lt_iff₀ lp]
        nlinarith [show 0≤(J:ℝ) by positivity]

end Green51TypicalGraphDoubles

#print axioms Green51TypicalGraphDoubles.square_existence
#print axioms Green51TypicalGraphDoubles.all_dimensions
#print axioms Green51TypicalGraphDoubles.two_bit_sandwich
#print axioms Green51TypicalGraphDoubles.two_bit_rate
#print axioms Green51TypicalGraphDoubles.same_sample
