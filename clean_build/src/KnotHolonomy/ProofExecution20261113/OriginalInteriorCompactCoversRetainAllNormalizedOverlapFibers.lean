import KnotHolonomy.ProofExecution20261113.OriginalLocalOrdinaryAndAxisCoresCoverEveryInteriorCompact

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure
open KnotHolonomy.Dots.Development.SingularAnalysis
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalLocalOrdinaryAndAxisCoresCoverEveryInteriorCompact

namespace KnotHolonomy.ProofExecution20261113.OriginalInteriorCompactCoversRetainAllNormalizedOverlapFibers

universe u

/-- Continuity in the physical coordinates is a relative assertion for each chart. -/
private theorem physical_projection_domains
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let valid := fun i : I => Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((extChartAt (𝓡 4) a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s)) i
    ∀ i, IsOpen (valid i) ∧ ContinuousOn (proj i) (valid i) := by
  intro G P I C valid proj i
  cases i with
  | inl a =>
    have hopen : IsOpen (extChartAt (𝓡 4) a).target :=
      isOpen_extChartAt_target (I := 𝓡 4) a
    have hinv : ContinuousOn (extChartAt (𝓡 4) a).symm (extChartAt (𝓡 4) a).target :=
      continuousOn_extChartAt_symm (I := 𝓡 4) a
    have hval : Continuous (Subtype.val : P → Completion.Ambient disk) :=
      continuous_subtype_val
    exact ⟨hopen, hval.comp_continuousOn hinv⟩
  | inr s =>
    let F := ASDGeometry.normalUniformizingCoordinates ν
    let U := ASDGeometry.uniformizingSource G ν (C s)
    have hopen : IsOpen U :=
      ASDGeometry.uniformizingSource_isOpen G ν (C s)
    have hF : Continuous F :=
      ASDGeometry.normalUniformizingCoordinates_continuous ν
    have hmaps : MapsTo F U (C s).chart.source := fun _ hz => hz
    have hproj : ContinuousOn (ASDGeometry.uniformizingMap G ν (C s)) U :=
      (C s).chart.continuousOn.comp hF.continuousOn hmaps
    exact ⟨hopen, hproj⟩

/-- Transport both nested inclusions without replacing the physical closed
ball by a closed ball in normalized coordinates. -/
private theorem normalized_coordinate_domain
    {X : Type} [TopologicalSpace X]
    (α : Model 4 ≃ₜ Model 4) (valid B : Set (Model 4))
    (proj : Model 4 → X) (c : Model 4) (r : ℝ)
    (hopen : IsOpen valid) (hproj : ContinuousOn proj valid)
    (hball : Metric.closedBall c r ⊆ α '' B)
    (hcore : α '' B ⊆ valid) :
    let V := α ⁻¹' valid
    let q := proj ∘ α
    let T := α.symm '' Metric.closedBall c r
    B ⊆ V ∧ IsOpen V ∧ ContinuousOn q V ∧
      IsCompact T ∧ T ⊆ B ∧ T ⊆ V := by
  intro V q T
  have hBV : B ⊆ V := by
    intro x hx
    exact hcore ⟨x, hx, rfl⟩
  have hV : IsOpen V :=
    hopen.preimage α.continuous
  have hmaps : MapsTo α V valid := fun _ hx => hx
  have hq : ContinuousOn q V :=
    hproj.comp α.continuous.continuousOn hmaps
  have hT : IsCompact T :=
    (isCompact_closedBall c r).image α.symm.continuous
  have hTB : T ⊆ B := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hzx⟩ := hball hz
    have heq : α.symm z = x :=
      (congrArg α.symm hzx.symm).trans (α.symm_apply_apply x)
    exact heq.symm ▸ hx
  exact ⟨hBV, hV, hq, hT, hTB, hTB.trans hBV⟩

/-- Restriction to the compact coordinate set loses no valid lift. The
opposite inclusion uses validity of the entire transported closed ball. -/
private theorem restrict_all_normalized_lifts
    {X : Type} (α : Model 4 ≃ₜ Model 4)
    (valid : Set (Model 4)) (proj : Model 4 → X)
    (c : Model 4) (r : ℝ) (W L : Set X)
    (himage : W ⊆ proj '' Metric.closedBall c r)
    (hall : ∀ z ∈ valid, proj z ∈ W → z ∈ Metric.closedBall c r)
    (hLW : L ⊆ W) :
    let V := α ⁻¹' valid
    let q := proj ∘ α
    let T := α.symm '' Metric.closedBall c r
    T ⊆ V →
      V ∩ q ⁻¹' L = T ∩ q ⁻¹' L ∧ q '' (V ∩ q ⁻¹' L) = L := by
  intro V q T hTV
  have heq : V ∩ q ⁻¹' L = T ∩ q ⁻¹' L := by
    apply Set.Subset.antisymm
    · intro x hx
      have hxvalid : α x ∈ valid := hx.1
      have hxL : proj (α x) ∈ L := hx.2
      have hxball : α x ∈ Metric.closedBall c r :=
        hall (α x) hxvalid (hLW hxL)
      have hxT : x ∈ T :=
        ⟨α x, hxball, α.symm_apply_apply x⟩
      exact ⟨hxT, hx.2⟩
    · intro x hx
      exact ⟨hTV hx.1, hx.2⟩
  refine ⟨heq, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · intro p hp
    obtain ⟨z, hz, hzp⟩ := himage (hLW hp)
    have hxT : α.symm z ∈ T := ⟨z, hz, rfl⟩
    have hxp : q (α.symm z) = p :=
      (congrArg proj (α.apply_symm_apply z)).trans hzp
    have hxL : q (α.symm z) ∈ L := hxp.symm ▸ hp
    exact ⟨α.symm z, ⟨hTV hxT, hxL⟩, hxp⟩

/-- Relative continuity suffices to cut a compact coordinate set by a
closed condition on its projected point. -/
private theorem compact_normalized_restriction
    {X : Type} [TopologicalSpace X] [T2Space X]
    (V T B : Set (Model 4)) (q : Model 4 → X) (L : Set X)
    (hq : ContinuousOn q V) (hT : IsCompact T) (hTB : T ⊆ B) (hTV : T ⊆ V)
    (hL : IsCompact L)
    (heq : V ∩ q ⁻¹' L = T ∩ q ⁻¹' L) :
    IsCompact (V ∩ q ⁻¹' L) ∧ V ∩ q ⁻¹' L ⊆ B := by
  have hqT : ContinuousOn q T := hq.mono hTV
  obtain ⟨A, hA, hcut⟩ :=
    continuousOn_iff_isClosed.mp hqT L hL.isClosed
  have hcap : T ∩ q ⁻¹' L = T ∩ A := by
    calc
      T ∩ q ⁻¹' L = q ⁻¹' L ∩ T := Set.inter_comm _ _
      _ = A ∩ T := hcut
      _ = T ∩ A := Set.inter_comm _ _
  have hcompact : IsCompact (T ∩ q ⁻¹' L) := by
    rw [hcap]
    exact hT.inter_right hA
  rw [heq]
  exact ⟨hcompact, fun _ hx => hTB hx.1⟩

theorem interior_compact_covers_retain_all_normalized_overlap_fibers :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (C s).chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((extChartAt (𝓡 4) a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s)) i
    ∀ (_ : S.GeometryConditions) (_ : 0 < ν),
    ∀ (Ω : Set (Completion.Ambient disk)), IsOpen Ω →
    ∀ (α : I → Model 4 ≃ₜ Model 4) (ρ : I → ℝ),
      (∀ s, base (.inr s) ∈ Ω → ASDGeometry.normalProjection (ctr (.inr s)) = 0) →
      (∀ i, base i ∈ Ω → 0 < ρ i ∧ Metric.closedBall (ctr i) (ρ i) ⊆
        α i '' Metric.ball 0 (1 / 8 : ℝ) ∧ α i '' Metric.ball 0 (1 / 8 : ℝ) ⊆ valid i) →
      let B : Set (Model 4) := Metric.ball 0 (1 / 8 : ℝ)
      let V := fun i => α i ⁻¹' valid i
      let q := fun i => proj i ∘ α i
      let lifts := fun i (L : Set (Completion.Ambient disk)) => V i ∩ q i ⁻¹' L
      let paired := fun (i j : I) (L : Set (Completion.Ambient disk)) =>
        IsCompact L ∧ L ⊆ Ω ∧
        IsCompact (lifts i L) ∧ lifts i L ⊆ B ∧ q i '' lifts i L = L ∧
        IsCompact (lifts j L) ∧ lifts j L ⊆ B ∧ q j '' lifts j L = L ∧
        (∀ x ∈ lifts i L, ∃ y ∈ lifts j L, q i x = q j y) ∧
        (∀ y ∈ lifts j L, ∃ x ∈ lifts i L, q j y = q i x)
      ∃ (O : I → Set (Completion.Ambient disk)) (D : Set I),
        (∀ i, base i ∈ Ω →
          IsOpen (O i) ∧ base i ∈ O i ∧ IsCompact (closure (O i)) ∧
          closure (O i) ⊆ Ω ∧
          closure (O i) ⊆ proj i '' Metric.closedBall (ctr i) (ρ i) ∧
          ∀ z ∈ valid i, proj i z ∈ closure (O i) → z ∈ Metric.closedBall (ctr i) (ρ i)) ∧
        D ⊆ {i | base i ∈ Ω} ∧ D.Countable ∧ (∀ x ∈ Ω, ∃ i ∈ D, x ∈ O i) ∧
        (∀ i, base i ∈ Ω →
          B ⊆ V i ∧ IsOpen (V i) ∧ ContinuousOn (q i) (V i) ∧
          ∀ L : Set (Completion.Ambient disk), IsCompact L → L ⊆ closure (O i) →
            IsCompact (lifts i L) ∧ lifts i L ⊆ B ∧ q i '' lifts i L = L ∧
            ∀ j, base j ∈ Ω → L ⊆ closure (O j) → ∀ x ∈ lifts i L,
              ∃ y ∈ B, q i x = q j y) ∧
        (∀ i ∈ D, ∀ j ∈ D,
          paired i j (closure (O i) ∩ closure (O j)) ∧
          ∀ L : Set (Completion.Ambient disk), IsCompact L →
            L ⊆ closure (O i) ∩ closure (O j) → paired i j L) ∧
        ∀ K : Set (Completion.Ambient disk), IsCompact K → K ⊆ Ω →
          ∃ J : Finset I, (↑J : Set I) ⊆ D ∧
            (∀ x ∈ K, ∃ i ∈ J, x ∈ O i) ∧
            ∀ i ∈ J, ∀ j ∈ J,
              paired i j (K ∩ (closure (O i) ∩ closure (O j))) ∧
              ∀ L : Set (Completion.Ambient disk), IsCompact L →
                L ⊆ K ∩ (closure (O i) ∩ closure (O j)) → paired i j L := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P I C base ctr valid proj hG hν Ω hΩ α ρ haxis hcore B V q lifts paired
  obtain ⟨O, D, hwindows, hDA, hD, hcover, hfinite⟩ :=
    local_ordinary_and_axis_cores_cover_every_interior_compact.{u}
      S hG hν Ω hΩ α ρ haxis hcore
  let T := fun i : I => (α i).symm '' Metric.closedBall (ctr i) (ρ i)
  have hdomain (i : I) (hi : base i ∈ Ω) :
      B ⊆ V i ∧ IsOpen (V i) ∧ ContinuousOn (q i) (V i) ∧
      IsCompact (T i) ∧ T i ⊆ B ∧ T i ⊆ V i := by
    obtain ⟨hopen, hproj⟩ := physical_projection_domains S i
    exact normalized_coordinate_domain (α i) (valid i) B (proj i)
      (ctr i) (ρ i) hopen hproj (hcore i hi).2.1 (hcore i hi).2.2
  have hlocal (i : I) (hiΩ : base i ∈ Ω) (L : Set (Completion.Ambient disk))
      (hL : IsCompact L) (hi : L ⊆ closure (O i)) :
      IsCompact (lifts i L) ∧ lifts i L ⊆ B ∧ q i '' lifts i L = L := by
    obtain ⟨_, _, hq, hT, hTB, hTV⟩ := hdomain i hiΩ
    obtain ⟨_, _, _, _, himage, hall⟩ := hwindows i hiΩ
    have hrestrict :
        lifts i L = T i ∩ q i ⁻¹' L ∧ q i '' lifts i L = L :=
      restrict_all_normalized_lifts (α i) (valid i) (proj i)
        (ctr i) (ρ i) (closure (O i)) L himage hall hi hTV
    obtain ⟨hcompact, hinside⟩ :=
      compact_normalized_restriction (V i) (T i) B (q i) L
        hq hT hTB hTV hL hrestrict.1
    exact ⟨hcompact, hinside, hrestrict.2⟩
  -- Surjectivity over precisely L gives a matching lift without having to
  -- choose a preferred branch on either side of the axis.
  have matchLift (i j : I) (L : Set (Completion.Ambient disk))
      (honto : q j '' lifts j L = L) :
      ∀ x ∈ lifts i L, ∃ y ∈ lifts j L, q i x = q j y := by
    intro x hx
    have hxL : q i x ∈ L := hx.2
    have hxJ : q i x ∈ q j '' lifts j L := by
      rw [honto]
      exact hxL
    obtain ⟨y, hy, heq⟩ := hxJ
    exact ⟨y, hy, heq.symm⟩
  have onPair (i j : I) (hi : i ∈ D) (hj : j ∈ D)
      (L : Set (Completion.Ambient disk)) (hL : IsCompact L)
      (hsub : L ⊆ closure (O i) ∩ closure (O j)) :
      paired i j L := by
    have hLi : L ⊆ closure (O i) := fun _ hx => (hsub hx).1
    have hLj : L ⊆ closure (O j) := fun _ hx => (hsub hx).2
    obtain ⟨_, _, _, hΩi, _, _⟩ := hwindows i (hDA hi)
    obtain ⟨hci, hbi, hoi⟩ := hlocal i (hDA hi) L hL hLi
    obtain ⟨hcj, hbj, hoj⟩ := hlocal j (hDA hj) L hL hLj
    exact ⟨hL, hLi.trans hΩi, hci, hbi, hoi, hcj, hbj, hoj,
      matchLift i j L hoj, matchLift j i L hoi⟩
  refine ⟨O, D, hwindows, hDA, hD, hcover, ?_, ?_, ?_⟩
  · intro i hiΩ
    obtain ⟨hBV, hopen, hq, _⟩ := hdomain i hiΩ
    refine ⟨hBV, hopen, hq, ?_⟩
    intro L hL hi
    obtain ⟨hcompact, hinside, honto⟩ := hlocal i hiΩ L hL hi
    refine ⟨hcompact, hinside, honto, ?_⟩
    intro j hjΩ hj x hx
    obtain ⟨_, hinsideJ, hontoJ⟩ := hlocal j hjΩ L hL hj
    obtain ⟨y, hy, heq⟩ := matchLift i j L hontoJ x hx
    exact ⟨y, hinsideJ hy, heq⟩
  · intro i hi j hj
    have hc : IsCompact (closure (O i)) := (hwindows i (hDA hi)).2.2.1
    have hcij : IsCompact (closure (O i) ∩ closure (O j)) :=
      hc.inter_right isClosed_closure
    exact ⟨onPair i j hi hj _ hcij (Set.Subset.refl _), onPair i j hi hj⟩
  · intro K hK hKΩ
    obtain ⟨J, hJD, hJK⟩ := hfinite K hK hKΩ
    refine ⟨J, hJD, hJK, ?_⟩
    intro i hi j hj
    have hc : IsClosed (closure (O i) ∩ closure (O j)) :=
      isClosed_closure.inter isClosed_closure
    have hcut : IsCompact (K ∩ (closure (O i) ∩ closure (O j))) :=
      hK.inter_right hc
    have hpair := onPair i j (hJD hi) (hJD hj)
    refine ⟨hpair _ hcut (fun _ hx => hx.2), ?_⟩
    intro L hL hLK
    have hsub : L ⊆ closure (O i) ∩ closure (O j) := by
      intro p hp
      exact (hLK hp).2
    exact hpair L hL hsub

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (C s).chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((extChartAt (𝓡 4) a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s)) i
    ∀ (_ : S.GeometryConditions) (_ : 0 < ν),
    ∀ (Ω : Set (Completion.Ambient disk)), IsOpen Ω →
    ∀ (α : I → Model 4 ≃ₜ Model 4) (ρ : I → ℝ),
      (∀ s, base (.inr s) ∈ Ω → ASDGeometry.normalProjection (ctr (.inr s)) = 0) →
      (∀ i, base i ∈ Ω → 0 < ρ i ∧ Metric.closedBall (ctr i) (ρ i) ⊆
        α i '' Metric.ball 0 (1 / 8 : ℝ) ∧ α i '' Metric.ball 0 (1 / 8 : ℝ) ⊆ valid i) →
      let B : Set (Model 4) := Metric.ball 0 (1 / 8 : ℝ)
      let V := fun i => α i ⁻¹' valid i
      let q := fun i => proj i ∘ α i
      let lifts := fun i (L : Set (Completion.Ambient disk)) => V i ∩ q i ⁻¹' L
      let paired := fun (i j : I) (L : Set (Completion.Ambient disk)) =>
        IsCompact L ∧ L ⊆ Ω ∧
        IsCompact (lifts i L) ∧ lifts i L ⊆ B ∧ q i '' lifts i L = L ∧
        IsCompact (lifts j L) ∧ lifts j L ⊆ B ∧ q j '' lifts j L = L ∧
        (∀ x ∈ lifts i L, ∃ y ∈ lifts j L, q i x = q j y) ∧
        (∀ y ∈ lifts j L, ∃ x ∈ lifts i L, q j y = q i x)
      ∃ (O : I → Set (Completion.Ambient disk)) (D : Set I),
        (∀ i, base i ∈ Ω →
          IsOpen (O i) ∧ base i ∈ O i ∧ IsCompact (closure (O i)) ∧
          closure (O i) ⊆ Ω ∧
          closure (O i) ⊆ proj i '' Metric.closedBall (ctr i) (ρ i) ∧
          ∀ z ∈ valid i, proj i z ∈ closure (O i) → z ∈ Metric.closedBall (ctr i) (ρ i)) ∧
        D ⊆ {i | base i ∈ Ω} ∧ D.Countable ∧ (∀ x ∈ Ω, ∃ i ∈ D, x ∈ O i) ∧
        (∀ i, base i ∈ Ω →
          B ⊆ V i ∧ IsOpen (V i) ∧ ContinuousOn (q i) (V i) ∧
          ∀ L : Set (Completion.Ambient disk), IsCompact L → L ⊆ closure (O i) →
            IsCompact (lifts i L) ∧ lifts i L ⊆ B ∧ q i '' lifts i L = L ∧
            ∀ j, base j ∈ Ω → L ⊆ closure (O j) → ∀ x ∈ lifts i L,
              ∃ y ∈ B, q i x = q j y) ∧
        (∀ i ∈ D, ∀ j ∈ D,
          paired i j (closure (O i) ∩ closure (O j)) ∧
          ∀ L : Set (Completion.Ambient disk), IsCompact L →
            L ⊆ closure (O i) ∩ closure (O j) → paired i j L) ∧
        ∀ K : Set (Completion.Ambient disk), IsCompact K → K ⊆ Ω →
          ∃ J : Finset I, (↑J : Set I) ⊆ D ∧
            (∀ x ∈ K, ∃ i ∈ J, x ∈ O i) ∧
            ∀ i ∈ J, ∀ j ∈ J,
              paired i j (K ∩ (closure (O i) ∩ closure (O j))) ∧
              ∀ L : Set (Completion.Ambient disk), IsCompact L →
                L ⊆ K ∩ (closure (O i) ∩ closure (O j)) → paired i j L := interior_compact_covers_retain_all_normalized_overlap_fibers.{u}

end KnotHolonomy.ProofExecution20261113.OriginalInteriorCompactCoversRetainAllNormalizedOverlapFibers
