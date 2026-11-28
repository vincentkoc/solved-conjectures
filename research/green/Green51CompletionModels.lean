import Green51FrameCatalogue

/-! # Nineteen-point frame models and their candidate completions -/

open Green51FrameRows Green51FrameMaps Green51FrameCatalogue
namespace Green51CompletionModels

def extra (i : Fin 23) := (models 6).getD i.val []
def model (i : Fin 23) := sites (labels (extra i))

/-- Twelve-bit coordinates of the possible new points in each frame model. -/
def additions : Fin 23 → List ℕ := ![[],
  [],
  [],
  [],
  [],
  [3591,3598,3605,3612,3623,3630,3637,3644,3653,3660,3671,3678,
    3685,3692,3703,3710,3719,3726,3733,3740,3751,3758,3765,3772,
    3781,3788,3799,3806,3813,3820,3831,3838,3846,3855,3860,3869,
    3878,3887,3892,3901,3908,3917,3926,3935,3940,3949,3958,3967,
    3974,3983,3988,3997,4006,4015,4020,4029,4036,4045,4054,4063,
    4068,4077,4086,4095],
  [],
  [3591,3598,3605,3612,3623,3630,3637,3644,3653,3660,3671,3678,
    3685,3692,3703,3710,3719,3726,3733,3740,3751,3758,3765,3772,
    3781,3788,3799,3806,3813,3820,3831,3838,3846,3855,3860,3869,
    3878,3887,3892,3901,3908,3917,3926,3935,3940,3949,3958,3967,
    3974,3983,3988,3997,4006,4015,4020,4029,4036,4045,4054,4063,
    4068,4077,4086,4095],
  [1849,2002,2873,3026,3956,3999],
  [1831,1849,1996,2002,2855,2873,3020,3026,3943,3961,3980,3986],
  [1849,2002,2873,3026,3935,4020],
  [1393,1398,1434,1437,1637,1660,1678,1687,1831,1849,1996,2002,
    2417,2422,2458,2461,2661,2684,2702,2711,2855,2873,3020,3026,
    3174,3192,3213,3219,3363,3386,3528,3537,3625,3630,3778,3781],
  [],
  [],
  [],
  [1637,1701,3967,4005,4031],
  [882,885,939,940,3954,3957,4011,4012],
  [885,940,1637,1701,3965,3966,4007,4030],
  [882,939,3879,3900,4069],
  [4062,4063,4077,4079],
  [3816,3823,3905,3910],
  [3999,4063,4084,4085],
  [3916,3940,3959,4045]]

def counts : Fin 23 → ℕ := ![0,0,0,0,0,64,0,64,6,12,6,36,0,0,0,5,8,8,5,4,4,4,4]

theorem counts_eq (i : Fin 23) : (sites (additions i)).card=counts i := by
  have bounds : ∀ j : Fin 23, (additions j).all (· < 4096)=true := by decide +kernel
  have nd : ∀ j : Fin 23,(additions j).Nodup := by decide +kernel
  have len : ∀ j : Fin 23,(additions j).length=counts j := by decide +kernel
  have distinct := (nd i).map_on (fun x hx y hy eq => Green51TwentyCodeModels.decode_injective
    (n:=12) (of_decide_eq_true (List.all_eq_true.mp (bounds i) x hx))
    (of_decide_eq_true (List.all_eq_true.mp (bounds i) y hy)) eq)
  exact (List.toFinset_card_of_nodup distinct).trans ((List.length_map ..).trans (len i))

end Green51CompletionModels
#print axioms Green51CompletionModels.counts_eq
