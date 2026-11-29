import ThetaHardyPowerHeightFloor
import ThetaHardyPowerHeightMesh

/-! A finite hyperbola mesh on each prime-counting shell covers all proportional power cutoffs. -/
noncomputable section
open Real Filter Topology Finset
namespace Arxiv.«2501.03234».ThetaHardyPowerHeightShell
open ThetaHardyPowerHeightFloor

def base (k : ℕ) := (4:ℝ)^k
def spacing (s β : ℝ) (k : ℕ) := cut (base k) s β

lemma grows {s β : ℝ} (hs : 0< s) (hb : 0<β) : Tendsto (spacing s β) atTop atTop :=
  (scales (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4)) hs hb).1

theorem bounds {a b β : ℝ} (ha : 0<a) (hb : 0<b) (pos : 0<β) (half : β<1/2) {J : ℕ} (j : 0<J) :
    ∃ s : ℝ,0< s ∧ ∃ K : ℕ,∀ᶠ k : ℕ in atTop,
      (spacing s β k)^2≤4^k ∧
      (1+log ((2^k:ℕ):ℝ))^2≤(2/β)^2*(1+log (spacing s β k:ℝ))^2 ∧
      ∀ (n : ℕ),n∈Ico (4^k) (4^(k+1)) → ∀ H : ℕ,a*(n:ℝ)^β≤H → (H:ℝ)≤b*(n:ℝ)^β →
        J*spacing s β k≤H ∧ H≤K*spacing s β k := by
  let s := a/(J:ℝ)
  have jp : (0:ℝ)<J := Nat.cast_pos.mpr j
  have sp : 0< s := div_pos ha jp
  obtain ⟨K,hK⟩ := exists_nat_gt (b*(4:ℝ)^β/(s/2))
  refine ⟨s,sp,K,?_⟩
  have X : Tendsto base atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨G,R,L⟩ := scales X sp pos
  have T := below_root X sp pos half
  filter_upwards [R.eventually (lt_mem_nhds (show s/2< s by linarith)),L.eventually (lt_mem_nhds (show β/2<β by linarith)),
    T.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),(tendsto_log_atTop.comp X).eventually_gt_atTop 2,
    G.eventually_gt_atTop 0] with k r l sm big m
  let M := spacing s β k
  have xp : 0<base k := pow_pos (by norm_num) _
  have power : 0<(base k)^β := rpow_pos_of_pos xp _
  change s/2<(M:ℝ)/(base k)^β at r
  change (M:ℝ)/√(base k)<1 at sm
  change β/2<log (M:ℝ)/log (base k) at l
  change 2<log (base k) at big
  change 0<M at m
  have lower := (lt_div_iff₀ power).mp r
  have q := (div_lt_iff₀ (sqrt_pos.mpr xp)).mp sm
  rw [one_mul] at q
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg M) q.le 2
  rw [Real.sq_sqrt xp.le] at sq
  have mlog : 0≤log (M:ℝ) := log_nonneg (by exact_mod_cast m)
  have lg : 2*log ((2^k:ℕ):ℝ)=log (base k) := by
    unfold base
    push_cast
    rw [log_pow,show (4:ℝ)=2^2 by norm_num,log_pow,log_pow]
    ring
  have norm : 1+log ((2^k:ℕ):ℝ)≤(2/β)*(1+log (M:ℝ)) := by
    have v := (lt_div_iff₀ (by linarith : 0<log (base k))).mp l
    rw [div_mul_eq_mul_div,le_div_iff₀ pos]
    nlinarith only [v,lg,big,pos,mul_pos pos (show 0<log (base k)-2 by linarith)]
  change (spacing s β k:ℝ)^2≤(4:ℝ)^k at sq
  refine ⟨by exact_mod_cast sq,?_,?_⟩
  · rw [←mul_pow]
    exact pow_le_pow_left₀ (by push_cast;rw [log_pow];positivity) norm 2
  · intro n hn H low hi
    obtain ⟨lo,up⟩ := mem_Ico.mp hn
    have bot : base k≤(n:ℝ) := by unfold base;exact_mod_cast lo
    have top : (n:ℝ)≤4*base k := by
      unfold base;rw [mul_comm];exact_mod_cast (show n≤4^k*4 by simpa only [pow_succ] using up.le)
    have ml : (M:ℝ)≤ s*(base k)^β := Nat.floor_le (mul_nonneg sp.le power.le)
    have Jm := mul_le_mul_of_nonneg_left ml jp.le
    have js : (J:ℝ)*s=a := by dsimp [s];field_simp
    rw [←mul_assoc,js] at Jm
    constructor
    · exact_mod_cast (Jm.trans ((mul_le_mul_of_nonneg_left (rpow_le_rpow xp.le bot pos.le) ha.le).trans low))
    · have v := rpow_le_rpow (Nat.cast_nonneg n) top pos.le
      rw [mul_rpow (by norm_num) xp.le] at v
      have kbound := (div_lt_iff₀ (half_pos sp)).mp hK
      have w := mul_le_mul_of_nonneg_right kbound.le power.le
      have z := mul_le_mul_of_nonneg_left lower.le (Nat.cast_nonneg (α:=ℝ) K)
      exact_mod_cast (show (H:ℝ)≤(K:ℝ)*M by nlinarith only [hi,mul_le_mul_of_nonneg_left v hb.le,w,z])

end Arxiv.«2501.03234».ThetaHardyPowerHeightShell
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightShell.bounds
