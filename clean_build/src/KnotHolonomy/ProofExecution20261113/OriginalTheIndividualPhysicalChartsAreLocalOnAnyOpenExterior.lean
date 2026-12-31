import KnotHolonomy.ProofExecution20261113.OriginalAnyFixedExteriorThresholdSufficesAfterDiscardingTheFinitePrefix

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 195000
set_option maxHeartbeats 1950000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Filter MeasureTheory Function Bundle Manifold
open scoped _root_.Topology EuclideanSpace Manifold BigOperators ContDiff InnerProductSpace Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointNativeDirections
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalTheUnshiftedPhysicalArrowNeedsOnlyTheSingleEndGaugeReading
open CovariantSobolev CobordismPerturbations
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndJointRankOneCoefficients
open OriginalASDEndHigherGraphAndPhysicalDecay
open scoped Bundle ENNReal NNReal
open OriginalEveryPhysicalNullExceptionPullsBackToTheTrueAffineLiftInBothCharts
open OriginalASDMeasuredRawHasItsActualDomainGaugeAdmission
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalEveryAdmittedWeakGaugeActsOnTheTrueZeroTraceAndLeavesOnlyLocalOrTailJetLoss
open OriginalTheChosenPositiveWeakGaugeJetControlsItsActualActedMatrixInEveryTrueFrame
open OriginalTheTrueAffineConnectionKeepsItsReferenceLawAndAllActualDirectionalReadings
open OriginalTheActualEscapingSamplesAndTheirTrueFirstDerivativesReturnThePhysicalCauchySlots
open OriginalTheEntireGlobalContinuousGaugeHasAllActualLocalJetsAndNeedsOnlyItsTwoExteriorBounds
open OriginalEveryOpenAgreementWithAnActualGaugeDeterminesAllItsNativeWeakJetsOnThatSameOpenSet
open KnotHolonomy.Family.KnotComplement
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalASDWeakCurvatureTransformsUnderItsActualGauge
open OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open OriginalTheActualPhysicalReadingsSupplyOneGlobalGaugeAndItsEscapingSlot
open OriginalTheVerySameEscapingIndicesSelectAllPhysicalResidualsAfterTheThreshold
local notation "F₄" => PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2BoundaryPlane
open SingularAnalysis.FixedCone BoundaryTransport
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open OriginalFullPerturbedBodyHasItsActualEnergyControl
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
open private universalMovingTest from
  KnotHolonomy.ProofExecution20261113.OriginalOnePairedTableKeepsEveryAdmissiblePhysicalChartTest

namespace KnotHolonomy.ProofExecution20261113.OriginalTheIndividualPhysicalChartsAreLocalOnAnyOpenExterior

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

private theorem exterior_domain
    {M : Type u} [TopologicalSpace M]
    (valid : Set (Model 4)) (proj : Model 4 → M)
    (hv : IsOpen valid) (hc : ContinuousOn proj valid)
    (α : Model 4 ≃ₜ Model 4) (D : Set M) (hD : IsOpen D) :
    ContinuousOn (proj ∘ α) (α ⁻¹' valid) ∧
    IsOpen ((α ⁻¹' valid) ∩ (proj ∘ α) ⁻¹' D) := by
  have hmaps : MapsTo α (α ⁻¹' valid) valid := fun _ hz => hz
  have hcont : ContinuousOn (proj ∘ α) (α ⁻¹' valid) :=
    hc.comp α.continuous.continuousOn hmaps
  exact ⟨hcont, hcont.isOpen_inter_preimage (hv.preimage α.continuous) hD⟩

/-- Restrict on the compact lift first, where the projection is continuous. -/
private theorem smaller_compact_lift
    {M : Type u} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    (U : Set (Model 4)) (f : Model 4 → M) (hc : ContinuousOn f U)
    (O : Set (Model 4)) (D Z : Set M) (p : M)
    (hD : IsOpen D) (hp : p ∈ D) (hpZ : p ∈ interior Z)
    (hK : IsCompact (U ∩ f ⁻¹' Z)) (him : f '' (U ∩ f ⁻¹' Z) = Z)
    (hsub : U ∩ f ⁻¹' Z ⊆ O) :
    ∃ Z' : Set M, p ∈ interior Z' ∧ IsCompact (U ∩ f ⁻¹' Z') ∧
      f '' (U ∩ f ⁻¹' Z') = Z' ∧ U ∩ f ⁻¹' Z' ⊆ O ∩ (U ∩ f ⁻¹' D) := by
  obtain ⟨Z', hZ', hp', hinside⟩ :=
    exists_compact_subset (isOpen_interior.inter hD)
      (show p ∈ interior Z ∩ D from ⟨hpZ, hp⟩)
  have hZZ : Z' ⊆ Z := fun _ hx => interior_subset (hinside hx).1
  have hZD : Z' ⊆ D := fun _ hx => (hinside hx).2
  have hmono : U ∩ f ⁻¹' Z' ⊆ U ∩ f ⁻¹' Z :=
    fun _ hx => ⟨hx.1, hZZ hx.2⟩
  refine ⟨Z', hp', ?_, ?_, ?_⟩
  · have hcont : ContinuousOn f (U ∩ f ⁻¹' Z) :=
      hc.mono inter_subset_left
    have hclosed : IsClosed ((U ∩ f ⁻¹' Z) ∩ f ⁻¹' Z') :=
      hcont.preimage_isClosed_of_isClosed hK.isClosed hZ'.isClosed
    have heq : U ∩ f ⁻¹' Z' = (U ∩ f ⁻¹' Z) ∩ f ⁻¹' Z' :=
      Set.Subset.antisymm (fun _ hx => ⟨hmono hx, hx.2⟩)
        (fun _ hx => ⟨hx.1.1, hx.2⟩)
    exact hK.of_isClosed_subset (heq.symm ▸ hclosed) hmono
  · apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact hz.2
    · intro q hq
      have hmem : q ∈ f '' (U ∩ f ⁻¹' Z) := by
        rw [him]
        exact hZZ hq
      obtain ⟨z, hz, rfl⟩ := hmem
      exact ⟨z, ⟨hz.1, hq⟩, rfl⟩
  · intro z hz
    exact ⟨hsub (hmono hz), hz.1, hZD hz.2⟩

theorem the_individual_physical_charts_are_local_on_any_open_exterior :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    ∀ x : ℕ → S.Configuration,
    ∀ (g H : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (τ : ℕ → ℕ) (D : Set M),
    IsOpen D → (∀ j (p : P), p.val ∈ D → H j p = g (τ j) p) →
    let Atlas := fun (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (j : ℕ) (p₀ : M) =>
        ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V)
          (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (Z : Set M) (O : Set X) (Y : X → Matrix2),
        let b₀ := ctr i
        let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
        p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O ∧
        SameOriginalChartRows S x i R A ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball b₀ R ∧
        (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
        (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
            ∀ s, op (Y z) (F s) = F (g j p s)
    let Ord := fun (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (j : ℕ) (p : P) =>
          let i : I := .inl p
          ∃ (R : ℝ) (A₀ : ℕ → Fin 4 → X → V)
            (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (O : Set X) (Y : X → Matrix2),
            let c := ctr i
            let W := Metric.ball c R
            SameOriginalChartRows S x i R A₀ ∧
            IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
            0 < t ∧ (∀ z, α z = L₀ (L₀.symm c + t • z)) ∧
            α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
            (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
            (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
            (∀ z ∈ O, ∀ q : P, proj i (α z) = q.val →
              ∀ F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) q F →
                ∀ s, op (Y z) (F s) = F (g j q s)) ∧
            0 ∈ O
    (∀ j, ∀ p₀ ∈ D, Atlas g (τ j) p₀ → Atlas H j p₀) ∧
    (∀ j, ∀ p : P, p.val ∈ D → Ord g (τ j) p → Ord H j p) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P X V I C χ op Tr obs Frame ctr M proj valid₀ x g H τ D hD hEq Atlas Ord
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Model 4) M
  have hdomain : ∀ (i : I) (α : X ≃ₜ X),
      ContinuousOn (proj i ∘ α) (α ⁻¹' valid₀ i) ∧
      IsOpen ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' D) := by
    intro i α
    obtain ⟨hv, hc⟩ := physical_projection_domains S i
    exact exterior_domain (valid₀ i) (proj i) hv hc α D hD
  constructor
  · intro j p₀ hp₀ ha
    obtain ⟨i, R, A, L₀, t, α, Z, O, Y, hpZ, hK, him, hsub,
      hrows, hO, hb, ht, hα, hball, hstrong, hsu, hread⟩ := ha
    let U := α ⁻¹' valid₀ i
    let f := proj i ∘ α
    let W := U ∩ f ⁻¹' D
    obtain ⟨hc, hW⟩ := hdomain i α
    obtain ⟨Z', hp', hK', him', hsub'⟩ :=
      smaller_compact_lift U f hc O D Z p₀ hD hp₀ hpZ hK him hsub
    refine ⟨i, R, A, L₀, t, α, Z', O ∩ W, Y, hp', hK', him', hsub',
      hrows, hO.inter hW, fun _ hz => hb hz.1, ht, hα, hball,
      fun z hz => hstrong z hz.1, fun z hz => hsu z hz.1, ?_⟩
    intro z hz p hproj F hF s
    have hp : p.val ∈ D := by
      rw [← hproj]
      exact hz.2.2
    rw [hEq j p hp]
    exact hread z hz.1 p hproj F hF s
  · intro j p hp ho
    let i : I := .inl p
    obtain ⟨R, A, L₀, t, α, O, Y, hrows, hO, hb, ht,
      hα, hball, hstrong, hsu, hread, hzero⟩ := ho
    let W := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' D
    have hW : IsOpen W := (hdomain i α).2
    have hcenter : α 0 = χ p p := by
      calc
        α 0 = L₀ (L₀.symm (ctr i) + t • (0 : X)) := hα 0
        _ = ctr i := by rw [smul_zero, add_zero, L₀.apply_symm_apply]
        _ = χ p p := rfl
    have hsrc : p ∈ (χ p).source := mem_extChartAt_source p
    have hzeroW : (0 : X) ∈ W := by
      constructor
      · change α 0 ∈ (χ p).target
        rw [hcenter]
        exact (χ p).map_source hsrc
      · change ((χ p).symm (α 0)).val ∈ D
        rw [hcenter, (χ p).left_inv hsrc]
        exact hp
    refine ⟨R, A, L₀, t, α, O ∩ W, Y, hrows, hO.inter hW,
      fun _ hz => hb hz.1, ht, hα, hball, fun z hz => hstrong z hz.1,
      fun z hz => hsu z hz.1, ?_, hzero, hzeroW⟩
    intro z hz q hproj F hF s
    have hq : q.val ∈ D := by
      rw [← hproj]
      exact hz.2.2
    rw [hEq j q hq]
    exact hread z hz.1 q hproj F hF s

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    ∀ x : ℕ → S.Configuration,
    ∀ (g H : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (τ : ℕ → ℕ) (D : Set M),
    IsOpen D → (∀ j (p : P), p.val ∈ D → H j p = g (τ j) p) →
    let Atlas := fun (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (j : ℕ) (p₀ : M) =>
        ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V)
          (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (Z : Set M) (O : Set X) (Y : X → Matrix2),
        let b₀ := ctr i
        let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
        p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O ∧
        SameOriginalChartRows S x i R A ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball b₀ R ∧
        (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
        (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
            ∀ s, op (Y z) (F s) = F (g j p s)
    let Ord := fun (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (j : ℕ) (p : P) =>
          let i : I := .inl p
          ∃ (R : ℝ) (A₀ : ℕ → Fin 4 → X → V)
            (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (O : Set X) (Y : X → Matrix2),
            let c := ctr i
            let W := Metric.ball c R
            SameOriginalChartRows S x i R A₀ ∧
            IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
            0 < t ∧ (∀ z, α z = L₀ (L₀.symm c + t • z)) ∧
            α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
            (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
            (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
            (∀ z ∈ O, ∀ q : P, proj i (α z) = q.val →
              ∀ F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) q F →
                ∀ s, op (Y z) (F s) = F (g j q s)) ∧
            0 ∈ O
    (∀ j, ∀ p₀ ∈ D, Atlas g (τ j) p₀ → Atlas H j p₀) ∧
    (∀ j, ∀ p : P, p.val ∈ D → Ord g (τ j) p → Ord H j p) := the_individual_physical_charts_are_local_on_any_open_exterior.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheIndividualPhysicalChartsAreLocalOnAnyOpenExterior
