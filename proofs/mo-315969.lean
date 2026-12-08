import OMAStatements.S_mo_315969

open OMA.S_mo_315969

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_mo_315969.main := by
  constructor <;> norm_num [f]
