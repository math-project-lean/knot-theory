import KnotHolonomy.ProofExecution20261113.OriginalSmallRegularAndAxisCoresCoverTheActualCompletedSpace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure
open KnotHolonomy.Dots.Development.SingularAnalysis
set_option maxRecDepth 13000
set_option synthInstance.maxHeartbeats 700000
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
open OriginalSmallRegularAndAxisCoresCoverTheActualCompletedSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalCountableCoreCoverHasItsCompactNormalizedOverlapFibers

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

theorem the_actual_normalized_lifts_of_compact_overlap_sets_are_compact_inside_both_prescribed_cores :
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
    ∀ (α : I → Model 4 ≃ₜ Model 4) (ρ : I → ℝ),
      (∀ s, ASDGeometry.normalProjection (ctr (.inr s)) = 0) →
      (∀ i, 0 < ρ i ∧ Metric.closedBall (ctr i) (ρ i) ⊆
        α i '' Metric.ball 0 (1 / 8 : ℝ) ∧ α i '' Metric.ball 0 (1 / 8 : ℝ) ⊆ valid i) →
      let B : Set (Model 4) := Metric.ball 0 (1 / 8 : ℝ)
      let V := fun i => α i ⁻¹' valid i
      let q := fun i => proj i ∘ α i
      let lifts := fun i (L : Set (Completion.Ambient disk)) => V i ∩ q i ⁻¹' L
      ∃ (O : I → Set (Completion.Ambient disk)) (D : Set I),
        (∀ i, IsOpen (O i) ∧ base i ∈ O i ∧ IsCompact (closure (O i)) ∧
          closure (O i) ⊆ proj i '' Metric.closedBall (ctr i) (ρ i) ∧
          ∀ z ∈ valid i, proj i z ∈ closure (O i) → z ∈ Metric.closedBall (ctr i) (ρ i)) ∧
        D.Countable ∧ (∀ x, ∃ i ∈ D, x ∈ O i) ∧
        (∀ K : Set (Completion.Ambient disk), IsCompact K →
          ∃ J : Finset I, (↑J : Set I) ⊆ D ∧ ∀ x ∈ K, ∃ i ∈ J, x ∈ O i) ∧
        ∀ i, B ⊆ V i ∧ IsOpen (V i) ∧ ContinuousOn (q i) (V i) ∧
          ∀ L : Set (Completion.Ambient disk), IsCompact L → L ⊆ closure (O i) →
            IsCompact (lifts i L) ∧ lifts i L ⊆ B ∧ q i '' lifts i L = L ∧
            ∀ j, L ⊆ closure (O j) → ∀ x ∈ lifts i L,
              ∃ y ∈ B, q i x = q j y := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P I C base ctr valid proj hG hν α ρ haxis hcore B V q lifts
  obtain ⟨O, D, hwindows, hD, hcover, hfinite⟩ :=
    the_prescribed_ordinary_and_axis_cores_cover_the_completion_with_compact_closures_and_all_local_lifts
      S hG hν α ρ haxis hcore
  let T := fun i : I => (α i).symm '' Metric.closedBall (ctr i) (ρ i)
  have hdomain (i : I) :
      B ⊆ V i ∧ IsOpen (V i) ∧ ContinuousOn (q i) (V i) ∧
      IsCompact (T i) ∧ T i ⊆ B ∧ T i ⊆ V i := by
    obtain ⟨hopen, hproj⟩ := physical_projection_domains S i
    exact normalized_coordinate_domain (α i) (valid i) B (proj i)
      (ctr i) (ρ i) hopen hproj (hcore i).2.1 (hcore i).2.2
  have hlocal (i : I) (L : Set (Completion.Ambient disk))
      (hL : IsCompact L) (hi : L ⊆ closure (O i)) :
      IsCompact (lifts i L) ∧ lifts i L ⊆ B ∧ q i '' lifts i L = L := by
    obtain ⟨_, _, hq, hT, hTB, hTV⟩ := hdomain i
    obtain ⟨_, _, _, himage, hall⟩ := hwindows i
    have hrestrict :
        lifts i L = T i ∩ q i ⁻¹' L ∧ q i '' lifts i L = L :=
      restrict_all_normalized_lifts (α i) (valid i) (proj i)
        (ctr i) (ρ i) (closure (O i)) L himage hall hi hTV
    obtain ⟨hcompact, hinside⟩ :=
      compact_normalized_restriction (V i) (T i) B (q i) L
        hq hT hTB hTV hL hrestrict.1
    exact ⟨hcompact, hinside, hrestrict.2⟩
  refine ⟨O, D, hwindows, hD, hcover, hfinite, ?_⟩
  intro i
  obtain ⟨hBV, hopen, hq, _⟩ := hdomain i
  refine ⟨hBV, hopen, hq, ?_⟩
  intro L hL hi
  obtain ⟨hcompact, hinside, honto⟩ := hlocal i L hL hi
  refine ⟨hcompact, hinside, honto, ?_⟩
  intro j hj x hx
  obtain ⟨_, hinsideJ, hontoJ⟩ := hlocal j L hL hj
  have hxL : q i x ∈ L := hx.2
  have hxJ : q i x ∈ q j '' lifts j L := by
    rw [hontoJ]
    exact hxL
  obtain ⟨y, hy, heq⟩ := hxJ
  exact ⟨y, hinsideJ hy, heq.symm⟩

end KnotHolonomy.ProofExecution20261113.OriginalCountableCoreCoverHasItsCompactNormalizedOverlapFibers
