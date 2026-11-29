import OMAStatements.S_mo_184230



theorem OMA.solution : type_of% @OMA.S_mo_184230.main := by
  intro Γ hΓ F
  let X := F.oneComplex.X
  let topX := F.oneComplex.topX
  let Y := F.Y
  let topY := F.topY
  have hX : @ConnectedSpace X topX := F.oneComplex.connected_of_graph_connected hΓ
  have hXconn : @IsConnected X topX (Set.univ : Set X) :=
    (@connectedSpace_iff_univ X topX).mp hX
  have hcont : @ContinuousOn X Y topX topY F.embed (Set.univ : Set X) :=
    F.continuous_embed.continuousOn
  have himg : @IsConnected Y topY (F.embed '' (Set.univ : Set X)) :=
    @IsConnected.image X Y topX topY (Set.univ : Set X) hXconn F.embed hcont
  have hrange : @IsConnected Y topY (Set.range F.embed) := by
    simpa [Set.image_univ] using himg
  have hclosure : @IsConnected Y topY (@closure Y topY (Set.range F.embed)) :=
    hrange.closure
  have hdense : @closure Y topY (Set.range F.embed) = Set.univ :=
    F.dense_embed.closure_eq
  have huniv : @IsConnected Y topY (Set.univ : Set Y) := by
    rw [← hdense]
    exact hclosure
  exact (@connectedSpace_iff_univ Y topY).mpr huniv
