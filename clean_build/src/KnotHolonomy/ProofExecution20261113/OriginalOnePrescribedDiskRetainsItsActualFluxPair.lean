import KnotHolonomy.ProofExecution20261113.OriginalTheSameCoreLineComputesBothPhysicalFluxes
import KnotHolonomy.ProofExecution20261113.OriginalThePrescribedSpectralBoundaryCarriesTheActualDiagonalCharge
import KnotHolonomy.ProofExecution20261113.OriginalTheSpectralDiagonalReferenceRealizesItsExactDiskCharge

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000000

open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.GaugeGeometry
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
open OriginalOneTwoEndBoundaryKeepsItsLiteralNativeCollarsAndCubicLattice
open KnotHolonomy.Family KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "IA" => 𝓡 4
local notation "I₃" => 𝓡 3
open KnotHolonomy.ProofExecution20261113.OriginalTheTwoNativeCollarLongitudesHaveTheirExactRealRimPeriods
open KnotHolonomy.Family.DoubleTwistCanonicalPeripheral
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionNormalMetricSeam
open CompletionNativeEndNormalMetric
open CompletionRelativeNormalMetric
open CompletionOrientedNormalFrame
open OriginalRelativeNormalDisksShareOnePositiveTubularRadius
open OriginalOrderedFourCoordinatesCoverTheRelativeNormalDiskBundle
open OriginalASDLinearizationToNativeFredholm
open OriginalRelativeNormalMetricGivesASmoothSquaredRadius
open OriginalRelativeTubeCarriesAdaptedNormalChartsOfOneRadius
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDGeometry
open OriginalTubeAndEndBilinearFormsAgreeAboveHalf
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013.ASDSectors
open ASDAdjoint AdjointUnitaryConjugation
open TrivialFramedSU2Bundle TrivialNormalReduction
open OriginalPrescribedCutoffMatchesBothEntireEnds
open OriginalOneSmallMetricTubeSupportsTheSameSmoothCovectorOnBothEnds
open OriginalOneMetricTubeCarriesTheActualReducedAtlasAndEveryAngularCutoff
open OriginalOneReducedAtlasAndBothPrescribedEndsShareTheSameSmoothReplacement
open OriginalTheDiagonalReferenceKeepsItsEndEquationsAndCurvatureIntegral

open OriginalOneReducedAtlasCarriesTheActualDiagonalReferenceAndItsKappaIntegral
open OriginalTheDiagonalReferenceOnTheActualAtlasHasItsCanonicalVolumeAndNativeLifts

open OriginalBothPrescribedEndsShareOneJointReferenceAndItsActualCurvatureIntegral
open OriginalTheCanonicalNativeConnectionsGiveOnePositiveNormalRawSetup
open OriginalSameBaselineMatchesBothEntireEnds
open OriginalPrescribedCutoffExtendsBothSpatialEnds
open ASDCharacteristicNumbers
open OriginalOneSpectralBoundarySuppliesChargedRawSetupsAtEveryOrder
open private diagonal_from_imaginary_entry spatial_value_on_open_end from
  KnotHolonomy.ProofExecution20261113.OriginalPrescribedCutoffMatchesBothEntireEnds

open OriginalTheSpectralDiagonalReferenceRealizesItsExactDiskCharge

open KnotHolonomy.ProofExecution20261113.OriginalTheSameCoreLineComputesBothPhysicalFluxes
open private Carries ReadK from KnotHolonomy.ProofExecution20261113.OriginalTheSameCoreLineComputesBothPhysicalFluxes
open private anchored_of_tube from KnotHolonomy.ProofExecution20261113.OriginalTheSamePlateauDeterminesBothSurfaceDirections
open private Plateau hx₀ hx₁ from KnotHolonomy.ProofExecution20261113.OriginalOneMeasuredNormalChartReadsThePhysicalPlateau

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePrescribedDiskRetainsItsActualFluxPair

theorem the_same_prescribed_boundary_carries_the_actual_pair :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (B true).val.val = (referenceB m hm x.val).form →
      (∀ (e : Bool) (y : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) →
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) →
      (∀ e : Bool, ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
        0 < r ∧ r ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
        NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val β r) →
    ∀ d : ImmersedDisk K,
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    ∃ (T₀ : Set (Completion.Ambient d)) (hT : IsOpen T₀)
      (hsurf : Set.range (Completion.surfaceMap d) ⊆ T₀),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{0} G
    let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨T₀, hT⟩
    let red := TrivialNormalReduction.trivialNormalReduction.{0} G U hsurf
    ∃ (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (ηe bEnd : ∀ e : Bool, ∀ y : KnotHolonomy.Family.KnotComplement.Complement
        (endKnot (K := K) e), TangentSpace (𝓡 3) y →L[ℝ] ℝ)
      (Abar : ASDReference.AmbientConnection E)
      (A : ASDConfiguration.SmoothSU2Connection E)
      (D : ASDGeometry.MetricData G)
      (atlas : ASDAdjoint.OrbifoldAtlas E ν x.val) (χ : ℝ → ℝ),
    DiagonalReferenceWithIntegral.{0} d T₀ hT hsurf η b x.val bd ηe bEnd Abar A ∧
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let μ := ASDMetricVolumeConstruction.metricVolume G D.metric
    let J := AdjointGeometryConstruction.geometry E
    let H := EndGeometryConstruction.endGeometry E
    let Dref := NativeAdjointConnectionConstruction.nativeAdjointConnection E J A
    let DE := NativeEndConnectionConstruction.nativeEndConnection E H A
    let S : ASDSetup.Raw.{0} d ν x.val :=
      ⟨G, E, J, H, atlas, D, μ, A, Dref, DE, 4, (fun _ => 1), (fun _ => 0),
        red, χ, η, Abar, bd⟩
    0 < ν ∧ S.GeometryConditions ∧ ASDNormalConventions.PositiveNormalConvention S ∧
    ReductionEndCondition S.bundle S.normalReduction ∧
    (∀ e : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (bd e) ∧
      ∀ p v, ∃ t : ℝ, (bd e).val p v = t • BoundaryModel.generator) ∧
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
      4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference ∧ Carries S := by
  intro m hm x hx ν ell hν hc K B bd hR hdiag hI hcollar d G
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := G.surfaceT2; let _ := G.surfaceSecondCountable
  have hν' : 0 < ν := by exact_mod_cast hν
  have hflat (e : Bool) :
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (bd e) := by
    intro p v w
    change KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.curvature
      (B e).val p v w = 0
    exact DFunLike.congr_fun (DFunLike.congr_fun ((B e).property p) v) w
  have hflatAll (S : ASDSetup.Raw.{0} d ν x.val)
      (heq : S.boundary = bd) : S.BoundaryIsFlat := by
    unfold ASDSetup.Raw.BoundaryIsFlat
    rw [heq]
    exact hflat

  -- Both periods are computed from the collars of the prescribed pair.
  choose β r hβ using hcollar
  have hout : NativeCollarNormalForm K (referenceB m hm x.val).form x.val (β true) (r true) := by
    rw [← hR]
    exact (hβ true).2.2.2
  obtain ⟨hp,hz⟩ :=
    the_two_actual_native_collar_forms_have_the_signed_reference_and_zero_incoming_periods
      m hm x hx ν ell hν hc (B false).val.val β r (fun e => (hβ e).2.1)
      hout (hβ false).2.2.2 hI
  obtain ⟨hscale, hspatial⟩ :=
    prescribed_cutoff_extends_both_spatial_ends bd x.val β r hβ

  -- Choose the atlas first. Its tube radius then determines a single
  -- cutoff used on the complement and on both ends.
  obtain ⟨_hgoal, W, b, A, hAchart, hW, s, hs, _hinner, g, D', hpos, hconn, hmetric,
    P, O, L₀, hsmall, hread, hcharts, hproj, hbase, hsrc, hrad,
    _D, _H, hT, hsurf, _hneigh, hend, U, F, _I,
    _hMatrix, hU, hInverse, _hDeck, hRead, _hBack, _hEnds, _hSmooth, hSections,
    _hInvDeck, _hActual, _hAll, _hUnique, _hRatio, atlas, hReduction, _hEvery,
    hChart, _hCover, hData, _hRed, _hCross,
    _hclosed, _hsub, _houter, _η₀, _R, _hopen, _hη₀, _hR, _hpos, _heq,
    _hD, _hD', hcut⟩ :=
    oneMetricTubeCarriesTheActualReducedAtlasAndEveryAngularCutoff.{0} d ν ell x.val hν' hc
  obtain ⟨ρ, hρ, _hmin, hhalf, hlt⟩ := hscale s hs
  obtain ⟨χ, η, hχ, _hunit, hone, _hpositive, hzero, hη, _hscale, _houtside,
    _hvanish, _hplateau, _hwide, hlocal, _hinside, hoff, _hmodel, _hequal,
    hang, hηend⟩ := hcut ρ hρ hhalf
  obtain ⟨ηe, bEnd, Fs, hspatialEnd, _haway⟩ :=
    hspatial ρ hρ hlt χ hχ hone hzero
  have hF := fun e => (hspatialEnd e).2.2.2.2.2.1
  have hres := fun e => (hspatialEnd e).2.2.2.2.2.2.1
  have hTube := fun e => (hspatialEnd e).2.2.2.2.2.2.2
  have hB := fun e => (hspatialEnd e).2.2.2.1
  have hmatrix (e : Bool)
      (q : KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) e))
      (w : TangentSpace (𝓡 3) q) :
      (bd e).val q w = (bEnd e q w - x.val * ηe e q w) • BoundaryModel.generator :=
    diagonal_from_imaginary_entry _ _ (hdiag e q w) (hB e q w)
  obtain ⟨b₀, hb, hfull, _hseam⟩ :=
    extend_spatial_forms_to_both_whole_ends d Fs hF
  obtain ⟨a, ha, has, har, _hbound, _hcompat, ψ, α, V, _hψ, _hψunit, _hsupp,
    hop, hinc, hcl, _hformula, hα, _hfar, hplateau, _hnear, halphaEnd, _hall, haxis⟩ :=
    oneSmallMetricTubeSupportsTheSameSmoothCovectorOnBothEnds
      G s ρ r hs hρ hlt (fun e => (hβ e).2.2.1)
      P O hsmall hread L₀ W D' hcharts b₀ Fs β
      (fun e p _ => hfull e p) hTube hb

  -- Read the actual spatial covector on the open ends after the
  -- replacement. The derivative here is that of the open end map.
  have htail : ∀ e (p : UnitS3 × Completion.PositiveTime)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val → ∀ v : TangentSpace Completion.ambientEndModel p,
      α (openEndMap (d := d) e p)
        (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v) =
          bEnd e (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) := by
    intro e p h ht v
    let z := openEndMap (d := d) e p
    let u := mfderiv Completion.ambientEndModel (𝓡 4)
      (openEndMap (d := d) e) p v
    have hchange : α z u = b₀ z u :=
      congrArg (fun f : TangentSpace (𝓡 4) z →L[ℝ] ℝ => f u) (halphaEnd e p ht).1
    exact hchange.trans ((hfull e p v).trans
      (spatial_value_on_open_end d e (Fs e) (bEnd e) (hres e) p h v))
  have hηread : ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v : TangentSpace Completion.ambientEndModel p),
        η (endPoint G e p hp) (endVector G e p hp v) =
          ηe e (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) := by
    intro e p ht h v
    exact hηend e (ηe e) (hspatialEnd e).2.2.1
      (fun t v => ((hspatialEnd e).2.2.2.2.1 t v).1) p h ht v
  let V₀ := ⋃ t, (D' t).chart.target
  obtain ⟨Abar, Aref, href⟩ :=
    theDiagonalReferenceKeepsItsEndEquationsAndCurvatureIntegral.{0}
      d V₀ hT hsurf η hη hoff α hα x.val bd ηe bEnd htail hηread hmatrix

  -- Transport the axis estimates along the chart equality of this
  -- specific atlas. No change to the form or the projection is needed.
  let R := fun y => (b₀ (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)
  have hactual :
    ∀ (t : Completion.Surface d),
      let U := W t
      let L := L₀ t
      let C := (atlas.charts t).chart
      let a := fun y : Model 2 => (b₀ (L y)).comp
        ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L y).comp
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
      ContDiffOn ℝ ∞ a U ∧
      ∃ B : Model 4 → Model 4 →L[ℝ] ℝ,
        ContDiffOn ℝ ∞ B (baseCoordinates ⁻¹' U) ∧
        (∀ w u, B w u = a (baseCoordinates w) (baseCoordinates u)) ∧
        (∀ w v, B w (ASDGeometry.normalInclusion v) = 0) ∧
        (∀ ν w, B (normalUniformizingCoordinates ν w) = B w) ∧
        ∀ (ν : ℕ) (z : Model 4),
          z ∈ uniformizingSource G ν C → ASDGeometry.normalProjection z = 0 →
          let D := uniformizingMap G ν C
          ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
            w ∈ uniformizingSource G ν C ∧ D w ∈ V ∧ baseCoordinates w ∈ U ∧
            ψ (D w) = 1 ∧ α (D w) = R (D w) ∧
            P (D w) = L (baseCoordinates w) ∧
            ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ (P ∘ D) w ∧
            ContDiffAt ℝ ∞ B w ∧
            (ASDGeometry.normalProjection w ≠ 0 → ∀ u : Model 4,
              α (D w) (uniformizingDerivative G ν C w
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) = B w u) := by
    intro t
    rw [hChart t]
    exact haxis t

  let D : ASDGeometry.MetricData G := ⟨g, D', b, A⟩
  have fields :=
    theDiagonalReferenceOnTheActualAtlasHasItsCanonicalVolumeAndNativeLifts.{0}
      d V₀ hT hsurf ν x.val D atlas hReduction hmetric
      W (fun t => (hW t).1) (fun t => (hW t).2.2.2) α hα P L₀ b₀ ψ V hactual
      ρ hρ χ hχ hone η hlocal F hRead hSections ell U hU hInverse
      (fun t => (hData t).1) (fun t => (hData t).2.2.1)
      hang bd ηe bEnd Abar Aref href
  have equations := fields.2.2.2.2
  have volumeData := equations.2.2.2.2
  let E := TrivialFramedSU2Bundle.trivialFramedBundle.{0} G
  let U₀ : TopologicalSpace.Opens (Completion.Ambient d) := ⟨V₀, hT⟩
  let red := TrivialNormalReduction.trivialNormalReduction.{0} G U₀ hsurf
  let J := AdjointGeometryConstruction.geometry E
  let Dref := NativeAdjointConnectionConstruction.nativeAdjointConnection E J Aref
  have hraw :=
    theCanonicalNativeConnectionsGiveOnePositiveNormalRawSetup.{0}
      (d := d) (G := G) E ν x.val D red atlas Abar Aref bd χ η
      hmetric volumeData.2.1 fields.2.2.2.1 equations.1 equations.2.1
      hang equations.2.2.1 equations.2.2.2.1 hReduction (fields.1 J Dref)
      hpos hconn hend hflatAll

  -- Compute the charge before forgetting the ambient extension,
  -- the chart connection or the two longitudinal periods.
  have raw := hraw 4 (le_refl 4) (fun _ => 1) (fun _ => 0)
  have hg := raw.1
  have hf := raw.2.2.2.1
  have hchartConnection :
      ∀ t, EqOn (A t) (CompletionScalarNormalReadout.chartConnection d t) (W t) := by
    intro t y hy
    exact hAchart t y hy
  have charge :=
    theSpectralDiagonalReferenceRealizesItsExactDiskCharge.{0}
      m hm x hx ν ell hν hc d D' hT hsurf W L₀ P O s a ρ V b₀ α A χ η
      ha har hop hcl (fun y hy => (hplateau y hy).2) hα
      (fun t => (hW t).1) (fun t => (hcharts t).2.1)
      hsrc hrad (fun t => (hW t).2.2.2) (fun t => (hactual t).1) hone hlocal
      bd ηe bEnd Abar Aref href hs
      (fun t => ⟨(hW t).2.1, (hW t).2.2.1⟩)
      (fun z hz₀ hz₁ => (hproj z hz₀ hz₁).2.1) hbase hread hinc has
      (fun z hz₀ hz₁ => (hproj z hz₀ hz₁).2.2)
      atlas g b 4 (fun _ => 1) (fun _ => 0) hg hf
      hpos hchartConnection
      β Fs (fun e => (hβ e).1) hTube
      hb hfull hp hz
  have hab : ∀ e : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (bd e) ∧
      ∀ p v, ∃ t : ℝ, (bd e).val p v = t • BoundaryModel.generator :=
    fun e => ⟨hflat e, hdiag e⟩

  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let μ := ASDMetricVolumeConstruction.metricVolume G D.metric
  let H := EndGeometryConstruction.endGeometry E
  let DE := NativeEndConnectionConstruction.nativeEndConnection E H Aref
  let S : ASDSetup.Raw.{0} d ν x.val :=
    ⟨G,E,J,H,atlas,D,μ,Aref,Dref,DE,4,(fun _ => 1),(fun _ => 0),red,χ,η,Abar,bd⟩
  let k := ReadK d b₀ L₀ A x.val
  have hresidue : ∀ FA : ASDClosedGraph.TwoForm S.bundle,
      ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val FA →
      Plateau S FA V k := by
    obtain ⟨_B₀,_,_,hc₀⟩ := charge.2.2.2.2.2
    intro FA hFA t C z hz' hn hv q hq
    have hsame : q = normalChartPoint G (D' t) z hz' hn := Subtype.ext hq
    subst q
    obtain ⟨hR,H₀,_,he,_,_,_,_,_,h01,_⟩ := hc₀ FA hFA t z hz' hn hv
    refine ⟨hR,?_⟩
    intro v
    rw [hx₀,hx₁]
    let p := normalChartPoint G (D' t) z hz' hn
    have hv' := congrArg (fun T : E.Fiber p →L[ℂ] E.Fiber p => T v) h01
    have hh : (k t (baseCoordinates z)) • H₀ v =
        (k t (baseCoordinates z) : ℂ) • ASDReference.residueAction E red ⟨p.val,hR⟩ v := by
      exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (k t (baseCoordinates z)) (H₀ v)).trans
        (congrArg (fun w : E.Fiber p => (k t (baseCoordinates z) : ℂ) • w) (he v))
    exact hv'.trans hh
  have hr := supplied_read m hm x hx ν ell hν hc d W L₀ b₀ A ρ hρ
    (fun t => ⟨(hW t).1,(hW t).2.1,(hW t).2.2.1⟩)
    hbase hchartConnection β Fs (fun e => (hβ e).1) hTube hb hfull hp hz
  have hanchor := anchored_of_tube d W (fun t => ⟨(hW t).1,(hW t).2.1⟩)
    s hs D' P O L₀ (hproj (s/4) (by positivity) (by linarith)).2.1 hbase hsrc hrad
  have hcarry : Carries S := ⟨rfl,hanchor,V,k,hop,hinc,hresidue,hr⟩
  exact ⟨V₀, hT, hsurf, η, α, ηe, bEnd, Abar, Aref, D, atlas, χ, href,
    hν', hg, raw.2.1, raw.2.2.1, hab,charge.2.1,charge.1,hcarry⟩

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (B true).val.val = (referenceB m hm x.val).form →
      (∀ (e : Bool) (y : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) →
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) →
      (∀ e : Bool, ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
        0 < r ∧ r ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
        NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val β r) →
    ∀ d : ImmersedDisk K,
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    ∃ (T₀ : Set (Completion.Ambient d)) (hT : IsOpen T₀)
      (hsurf : Set.range (Completion.surfaceMap d) ⊆ T₀),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{0} G
    let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨T₀, hT⟩
    let red := TrivialNormalReduction.trivialNormalReduction.{0} G U hsurf
    ∃ (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (ηe bEnd : ∀ e : Bool, ∀ y : KnotHolonomy.Family.KnotComplement.Complement
        (endKnot (K := K) e), TangentSpace (𝓡 3) y →L[ℝ] ℝ)
      (Abar : ASDReference.AmbientConnection E)
      (A : ASDConfiguration.SmoothSU2Connection E)
      (D : ASDGeometry.MetricData G)
      (atlas : ASDAdjoint.OrbifoldAtlas E ν x.val) (χ : ℝ → ℝ),
    DiagonalReferenceWithIntegral.{0} d T₀ hT hsurf η b x.val bd ηe bEnd Abar A ∧
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let μ := ASDMetricVolumeConstruction.metricVolume G D.metric
    let J := AdjointGeometryConstruction.geometry E
    let H := EndGeometryConstruction.endGeometry E
    let Dref := NativeAdjointConnectionConstruction.nativeAdjointConnection E J A
    let DE := NativeEndConnectionConstruction.nativeEndConnection E H A
    let S : ASDSetup.Raw.{0} d ν x.val :=
      ⟨G, E, J, H, atlas, D, μ, A, Dref, DE, 4, (fun _ => 1), (fun _ => 0),
        red, χ, η, Abar, bd⟩
    0 < ν ∧ S.GeometryConditions ∧ ASDNormalConventions.PositiveNormalConvention S ∧
    ReductionEndCondition S.bundle S.normalReduction ∧
    (∀ e : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (bd e) ∧
      ∀ p v, ∃ t : ℝ, (bd e).val p v = t • BoundaryModel.generator) ∧
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
      4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference ∧ Carries S := the_same_prescribed_boundary_carries_the_actual_pair

end KnotHolonomy.ProofExecution20261113.OriginalOnePrescribedDiskRetainsItsActualFluxPair
