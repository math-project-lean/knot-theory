import KnotHolonomy.ProofExecution20261113.OriginalTheTwoNativeCollarLongitudesHaveTheirExactRealRimPeriods
import KnotHolonomy.ProofExecution20261113.OriginalOneSeamSupportedFluxExtendsAcrossTheWholeSurface
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000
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
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
open OriginalOneTwoEndBoundaryKeepsItsLiteralNativeCollarsAndCubicLattice
open KnotHolonomy.Family KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open KnotHolonomy.ProofExecution20261113.OriginalFiniteChartFluxReadsItsActualOrientedTransitions
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes

open OriginalOneCollaredBaselineHasItsSignedIntrinsicSurfaceFlux
open OriginalSameBaselinePullsBackOnItsActualSeamTubes

open KnotHolonomy.ProofExecution20261113.OriginalSameBaselineHasItsActualOrientedNativeEndCorrection
open KnotHolonomy.ProofExecution20261113.OriginalSameSeamTubeCovectorRetainsItsPhysicalAngularCorrection
local notation "G₀" => CompletionGeometryAssembly.geometryData

local notation "IS" => 𝓡 2
local notation "IA" => 𝓡 4
local notation "IT" => sourceModel.prod 𝓘(ℝ, ℝ)
local notation "IE" => Completion.surfaceEndModel
local notation "seam" => CompletionNormalMetricSeam.seamSurface

open KnotHolonomy.ProofExecution20261113.OriginalSameSignedSurfaceFluxHasItsOrientedEndCorrection
open KnotHolonomy.ProofExecution20261113.OriginalSameBaselineMatchesBothEntireEnds
local notation "I₃" => 𝓡 3
local notation "I₁" => 𝓡 1

open KnotHolonomy.ProofExecution20261113.OriginalWholeEndFormIsHorizontalOnOpenSeamNeighborhoods
open KnotHolonomy.ProofExecution20261113.OriginalSeamSupportedSurfaceFormKeepsTheSameSignedFlux
local notation "IC" => 𝓡∂ 2

open KnotHolonomy.ProofExecution20261113.OriginalTheTwoNativeCollarLongitudesHaveTheirExactRealRimPeriods
open KnotHolonomy.ProofExecution20261113.OriginalOneSeamSupportedFluxExtendsAcrossTheWholeSurface
open KnotHolonomy.Family.DoubleTwistCanonicalPeripheral

namespace KnotHolonomy.ProofExecution20261113.OriginalOneHorizontalExtensionHasItsExactSignedRealFlux

universe u

theorem one_whole_end_extension_retains_both_rim_periods_and_their_exact_signed_flux :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (B true).val.val = (referenceB m hm x.val).form ∧
      ASDReference.BoundaryNormalForm ν ell bd ∧
      (∀ (e : Bool) (y : Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
      (∀ (disk : ImmersedDisk K) (S : ASDSetup.Raw.{u} disk ν x.val),
        S.boundary = bd → S.BoundaryIsFlat) ∧
      ∃ (β : Bool → ((s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)) (r : Bool → ℝ),
        (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2) ∧
          0 < r e ∧ r e ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
          NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val (β e) (r e)) ∧
        (∫ θ in Icc (-Real.pi) Real.pi, β true (Circle.exp θ)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))) =
          -(x.val * (2 * Real.pi)) * (correctionInteger m : ℝ) ∧
        (∫ θ in Icc (-Real.pi) Real.pi, β false (Circle.exp θ)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))) = 0 ∧
        ∃ (δ : ℝ) (χ : ℝ → ℝ)
          (η bEnd : ∀ e : Bool, (p : Complement (ASDGeometry.endKnot (K := K) e)) →
            TangentSpace I₃ p →L[ℝ] ℝ)
          (F : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
          0 < δ ∧ (∀ e, 2 * δ < r e) ∧ ContDiff ℝ ∞ χ ∧
          (∀ t, 0 ≤ t → t ≤ δ → χ t = 1) ∧ (∀ t, 2 * δ ≤ t → χ t = 0) ∧
          (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle I₃ (Complement k) => η e u.proj u.2) ∧
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle I₃ (Complement k) => bEnd e u.proj u.2) ∧
            (∀ p, p ∉ puncturedTube k → η e p = 0) ∧
            (∀ p v, bEnd e p v - x.val * η e p v = ((bd e).val p v 0 0).im) ∧
            (∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
              let w := nativeTubeSourceDerivativeEquiv k p v
              nativeTubeOneFormPullback k (η e) p v = χ ‖p.1.2‖ * sourceAngularForm (p : Source) w ∧
              (‖p.1.2‖ ≤ δ → nativeTubeOneFormPullback k (bEnd e) p v = β e p.1.1 w.1)) ∧
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle I₃ UnitS3 => F e u.proj u.2) ∧
            (∀ (p : Complement k) (v : TangentSpace I₃ p),
              F e p.val (mfderiv I₃ I₃ (Subtype.val : Complement k → UnitS3) p v) = bEnd e p v) ∧
            ∀ (p : Source), ‖p.2‖ < δ → ∀ v : TangentSpace sourceModel p,
              F e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) ∧
        ∀ d : ImmersedDisk K,
          letI := (CompletionGeometryAssembly.geometryData d).ambientCharts
          letI := (CompletionGeometryAssembly.geometryData d).ambientManifold
          letI := (CompletionGeometryAssembly.geometryData d).surfaceCharts
          letI := (CompletionGeometryAssembly.geometryData d).surfaceManifold
          ∃ b : (s : Completion.Surface d) → TangentSpace (𝓡 2) s →L[ℝ] ℝ,
            ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
              (fun z : TangentBundle (𝓡 2) (Completion.Surface d) => b z.proj z.2) ∧
            (∀ e (p : Circle × Completion.EndTime)
                (v : TangentSpace Completion.surfaceEndModel (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d))),
              b (CompletionNormalMetricSeam.seamSurface d e (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d)))
                (mfderiv Completion.surfaceEndModel (𝓡 2)
                  (CompletionNormalMetricSeam.seamSurface d e) (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d)) v) =
                β e p.1 v.1) ∧
            (∀ s ∉ CompletionNormalMetricSeam.seamDomain d, b s = 0) ∧
            (∃ (Ω : ∀ q : Completion.Surface d,
                  TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
                (N : ProperSourceTwoForm d),
              readsActualCurvature d Ω N ∧ ProperSourceFormIntegrable d N ∧
              (
              let A : (p : PuncturedSource d) → TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ :=
                fun p => (b (Completion.surfaceCore d p)).comp
                  (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p)
              let Db := properSourceIntrinsicExteriorDerivative d A
              let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
                (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
              let flux := fun p : PuncturedSource d =>
                properSourceFormRatio d p (Db p) - x.val * properSourceFormRatio d p (N p)
              (∀ (e : Bool) (θ : ℝ), properSourceIntrinsicBoundaryCovectorDensity d A e θ = period e θ) ∧
              Integrable flux (properSourceAreaMeasure d) ∧
              (∫ p, flux p ∂properSourceAreaMeasure d) =
                (∫ θ in Icc (-Real.pi) Real.pi, period true θ) -
                (∫ θ in Icc (-Real.pi) Real.pi, period false θ) -
                x.val * properSourceIntrinsicIntegral d N ∧
                (∫ p, flux p ∂properSourceAreaMeasure d) =
                  -(x.val * (2 * Real.pi)) * (correctionInteger m : ℝ) -
                    x.val * properSourceIntrinsicIntegral d N) ∧
              ∃ (τ : Completion.Surface d → ℝ)
                (b' : (s : Completion.Surface d) → TangentSpace IS s →L[ℝ] ℝ),
                ContMDiff IS 𝓘(ℝ, ℝ) ∞ τ ∧ (∀ s, τ s ∈ Set.Icc (0 : ℝ) 1) ∧
                (∀ᶠ s in 𝓝ˢ (CompletionNormalMetricSeam.closedEnds d), τ s = 1) ∧
                (∀ᶠ s in 𝓝ˢ (CompletionNormalMetricSeam.seamDomain d)ᶜ, τ s = 0) ∧
                closure {s | τ s ≠ 0} ⊆ CompletionNormalMetricSeam.seamDomain d ∧
                (∀ s, b' s = τ s • b s) ∧
                ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
                  (fun z : TangentBundle IS (Completion.Surface d) => b' z.proj z.2) ∧
                (∀ s ∈ CompletionNormalMetricSeam.closedEnds d, b' s = b s) ∧
                (∀ e (p : Circle × Completion.EndTime) (v : TangentSpace IE (p.1, seamClock d p.2)),
                  b' (seam d e (p.1, seamClock d p.2))
                    (mfderiv IE IS (seam d e) (p.1, seamClock d p.2) v) = β e p.1 v.1) ∧
                (
                let A : (p : PuncturedSource d) → TangentSpace IC p →L[ℝ] ℝ :=
                  fun p => (b' (Completion.surfaceCore d p)).comp
                    (mfderiv IC IS (Completion.surfaceCore d) p)
                let Db := properSourceIntrinsicExteriorDerivative d A
                let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
                  (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
                let flux := fun p : PuncturedSource d =>
                  properSourceFormRatio d p (Db p) - x.val * properSourceFormRatio d p (N p)
                (∀ (e : Bool) (θ : ℝ), properSourceIntrinsicBoundaryCovectorDensity d A e θ = period e θ) ∧
                Integrable flux (properSourceAreaMeasure d) ∧
                (∫ p, flux p ∂properSourceAreaMeasure d) =
                  (∫ θ in Icc (-Real.pi) Real.pi, period true θ) -
                  (∫ θ in Icc (-Real.pi) Real.pi, period false θ) -
                  x.val * properSourceIntrinsicIntegral d N ∧
                  (∫ p, flux p ∂properSourceAreaMeasure d) =
                    -(x.val * (2 * Real.pi)) * (correctionInteger m : ℝ) -
                      x.val * properSourceIntrinsicIntegral d N) ∧
            ∃ A : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
              ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
                (fun z : TangentBundle IA (Completion.Ambient d) => A z.proj z.2) ∧
              (∀ e (p : UnitS3 × Completion.PositiveTime) (v : TangentSpace Completion.ambientEndModel p),
                A (ASDGeometry.openEndMap (d := d) e p)
                  (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
                    F e p.1 v.1) ∧
              (∀ e (p : UnitS3 × Completion.PositiveTime)
                  (hp : ASDGeometry.openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
                  (v : TangentSpace Completion.ambientEndModel p),
                let q := ASDGeometry.endBoundaryPoint (G₀ d) e p hp
                let w := ASDGeometry.endSpatialVector (G₀ d) e p hp v
                A (ASDGeometry.openEndMap (d := d) e p)
                  (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v)
                    - x.val * η e q w = ((bd e).val q w 0 0).im) ∧
              (∀ e (p : Source) (t : Completion.EndTime), ‖p.2‖ < δ →
                let z := (p, seamClock d t)
                ∀ v : TangentSpace IT z,
                  A (actualSeamTubeMap d e z) (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                    b (seam d e (p.1, seamClock d t))
                      (mfderiv IE IS (seam d e) (p.1,seamClock d t) (v.1.1,v.2))) ∧
              ∃ (A' : (q : Completion.Ambient d) → TangentSpace IA q →L[ℝ] ℝ)
                  (V : Bool → Set (Completion.Ambient d))
                  (P : Bool → Completion.Ambient d → Completion.Surface d)
                  (W : Set (Completion.Ambient d)) (ε : ℝ),
                ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
                  (fun z : TangentBundle IA (Completion.Ambient d) => A' z.proj z.2) ∧
                (∀ e (p : UnitS3 × Completion.PositiveTime),
                  A' (ASDGeometry.openEndMap (d := d) e p) = A (ASDGeometry.openEndMap (d := d) e p)) ∧
                IsOpen W ∧ Completion.surfaceMap d '' (CompletionNormalMetricSeam.seamDomain d)ᶜ ⊆ W ∧
                (∀ q ∈ W, A' q = 0) ∧
                0 < ε ∧ ε < globalCollarWidth d ∧
                range (Completion.surfaceMap d) ⊆ V true ∪ V false ∪ W ∧
                (∀ s ∈ closure {s | τ s ≠ 0},
                  ∃ e, Completion.surfaceMap d s ∈ V e ∧ P e (Completion.surfaceMap d s) = s) ∧
                (∀ s, (∃ e, Completion.surfaceMap d s ∈ V e ∧ P e (Completion.surfaceMap d s) = s) ∨
                  (Completion.surfaceMap d s ∈ W ∧ ∀ᶠ y in 𝓝 s, b' y = 0)) ∧
                Disjoint (V true) (V false) ∧
                ∀ e, IsOpen (V e) ∧ ContMDiffOn IA IS ∞ (P e) (V e) ∧
                  (∀ q ∈ V e, A' q = (b' (P e q)).comp (mfderiv IA IS (P e) q)) ∧
                  (∀ z : Source × Completion.SeamTime d, ‖z.1.2‖ ≤ δ / 2 → -ε < z.2.val →
                    actualSeamTubeMap d e z ∈ V e) ∧
                  (∀ z : Source × Completion.SeamTime d, ‖z.1.2‖ < δ →
                    actualSeamTubeMap d e z ∈ V e →
                    P e (actualSeamTubeMap d e z) = seam d e (z.1.1,z.2) ∧
                    ∀ v : TangentSpace IT z,
                      A' (actualSeamTubeMap d e z) (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                        b' (seam d e (z.1.1,z.2))
                          (mfderiv IE IS (seam d e) (z.1.1,z.2) (v.1.1,v.2)))) ∧
            (∃ (U : Bool → Set (Completion.Ambient d))
              (projTube : Bool → Completion.Ambient d → Completion.Surface d)
              (A : (p : Completion.Ambient d) → TangentSpace (𝓡 4) p →L[ℝ] ℝ),
              (∀ e, IsOpen (U e)) ∧ Disjoint (U true) (U false) ∧
              ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
                (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) => A z.proj z.2) ∧
              (∀ (e : Bool) (p : Source) (t : Completion.EndTime), ‖p.2‖ ≤ r e →
                let z := (p, seamClock d t)
                let q := actualSeamTubeMap d e z
                q ∈ U e ∧ projTube e q = seam d e (z.1.1, z.2) ∧
                ∀ (v : TangentSpace IT z),
                  A q (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                    b (seam d e (z.1.1, z.2))
                      (mfderiv IE IS (seam d e) (z.1.1, z.2) (v.1.1, v.2))) ∧
              (∀ e, ContMDiffOn (𝓡 4) (𝓡 2) ∞ (projTube e) (U e) ∧
                ∀ p ∈ U e, A p = (b (projTube e p)).comp (mfderiv (𝓡 4) (𝓡 2) (projTube e) p)) ∧
              ActualOrientedCollarRows d x.val bd β r U projTube A ∧
              ∀ (e : Bool) (p : nativeTubeSourceOpen (ASDGeometry.endKnot (K := K) e)),
                ‖p.1.2‖ < r e → ∀ (v : TangentSpace sourceModel p) (t : Completion.EndTime) (a : ℝ),
                let k := ASDGeometry.endKnot (K := K) e
                let z : Source × Completion.SeamTime d := ((p : Source), seamClock d t)
                let w := nativeTubeSourceDerivativeEquiv k p v
                (fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z ∈ U e ∧
                projTube e ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z) = CompletionNormalMetricSeam.seamSurface d e (p.1.1, seamClock d t) ∧
                A ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z)
                  (mfderiv (sourceModel.prod 𝓘(ℝ, ℝ)) (𝓡 4) ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2)) z (w, a)) =
                    (nativeTubeMatrixPullback k (bd e).val p v 0 0).im +
                      x.val * sourceAngularForm (p : Source) w) ∧
            ∀ S : ASDSetup.Raw.{u} d ν x.val, S.boundary = bd → S.GeometryConditions →
              ∀ s : Completion.Surface d,
                let C := S.metricData.normalCharts s
                ∃ α : Model 4 → Model 4 →L[ℝ] ℝ,
                  ContDiff ℝ ∞ α ∧
                  (∀ z v, α z v = S.metricData.normalConnections s (ASDGeometry.baseCoordinates z)
                    (ASDGeometry.baseCoordinates v)) ∧
                  ∀ (z : Model 4) (hz : z ∈ C.chart.source)
                    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
                    let q := ASDGeometry.normalChartPoint S.completion C z hz hn
                    (∀ v, S.angularForm q (ASDGeometry.normalChartVector S.completion C z hz hn v) =
                      S.cutoff (ASDGeometry.normalRadius z) * (ASDGeometry.angularCoefficient z v + α z v)) ∧
                    (S.cutoff (ASDGeometry.normalRadius z) = 1 →
                      ∀ (b₀ : ℝ) (v : Model 4),
                        (b₀ + x.val * α z v) -
                          x.val * S.angularForm q (ASDGeometry.normalChartVector S.completion C z hz hn v) =
                          b₀ - x.val * ASDGeometry.angularCoefficient z v) := by
  intro m hm x hx ν ell hν hc K
  obtain ⟨B,hR,hN,hdiag,hI,hflat,β,r,hβ,δ,χ,η,bEnd,F,hδ,hlt,hχ,h1,h0,h3,hD⟩ :=
    the_same_seam_supported_flux_has_a_whole_end_extension_horizontal_near_every_surface_point.{u}
      m hm x hx ν ell hν hc
  have hout : NativeCollarNormalForm K (referenceB m hm x.val).form x.val (β true) (r true) := by
    rw [← hR]
    exact (hβ true).2.2.2
  obtain ⟨hp,hz⟩ :=
    the_two_actual_native_collar_forms_have_the_signed_reference_and_zero_incoming_periods
      m hm x hx ν ell hν hc (B false).val.val β r (fun e => (hβ e).2.1)
      hout (hβ false).2.2.2 hI
  refine ⟨B,hR,hN,hdiag,hI,hflat,β,r,hβ,hp,hz,δ,χ,η,bEnd,F,hδ,hlt,hχ,h1,h0,h3,?_⟩
  intro d
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  obtain ⟨b,hb,hRim,hOff,⟨Ω,N,hON,hNI,hF,τ,b',hτ,hτrng,hone,hzero,hsupp,hval,hb',
    heq,hRim',hF',hambient⟩,hCollar,hRaw⟩ := hD d
  have hsub := congrArg₂ (fun a b : ℝ => a - b - x.val * properSourceIntrinsicIntegral d N) hp hz
  simp only [sub_zero] at hsub
  refine ⟨b,hb,hRim,hOff,⟨Ω,N,hON,hNI,?_,τ,b',hτ,hτrng,hone,hzero,hsupp,hval,hb',
    heq,hRim',?_,hambient⟩,hCollar,hRaw⟩
  · intro A Db period flux
    exact ⟨hF.1,hF.2.1,hF.2.2,hF.2.2.trans hsub⟩
  · intro A Db period flux
    exact ⟨hF'.1,hF'.2.1,hF'.2.2,hF'.2.2.trans hsub⟩

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (B true).val.val = (referenceB m hm x.val).form ∧
      ASDReference.BoundaryNormalForm ν ell bd ∧
      (∀ (e : Bool) (y : Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
      (∀ (disk : ImmersedDisk K) (S : ASDSetup.Raw.{u} disk ν x.val),
        S.boundary = bd → S.BoundaryIsFlat) ∧
      ∃ (β : Bool → ((s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)) (r : Bool → ℝ),
        (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2) ∧
          0 < r e ∧ r e ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
          NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val (β e) (r e)) ∧
        (∫ θ in Icc (-Real.pi) Real.pi, β true (Circle.exp θ)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))) =
          -(x.val * (2 * Real.pi)) * (correctionInteger m : ℝ) ∧
        (∫ θ in Icc (-Real.pi) Real.pi, β false (Circle.exp θ)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))) = 0 ∧
        ∃ (δ : ℝ) (χ : ℝ → ℝ)
          (η bEnd : ∀ e : Bool, (p : Complement (ASDGeometry.endKnot (K := K) e)) →
            TangentSpace I₃ p →L[ℝ] ℝ)
          (F : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
          0 < δ ∧ (∀ e, 2 * δ < r e) ∧ ContDiff ℝ ∞ χ ∧
          (∀ t, 0 ≤ t → t ≤ δ → χ t = 1) ∧ (∀ t, 2 * δ ≤ t → χ t = 0) ∧
          (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle I₃ (Complement k) => η e u.proj u.2) ∧
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle I₃ (Complement k) => bEnd e u.proj u.2) ∧
            (∀ p, p ∉ puncturedTube k → η e p = 0) ∧
            (∀ p v, bEnd e p v - x.val * η e p v = ((bd e).val p v 0 0).im) ∧
            (∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
              let w := nativeTubeSourceDerivativeEquiv k p v
              nativeTubeOneFormPullback k (η e) p v = χ ‖p.1.2‖ * sourceAngularForm (p : Source) w ∧
              (‖p.1.2‖ ≤ δ → nativeTubeOneFormPullback k (bEnd e) p v = β e p.1.1 w.1)) ∧
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle I₃ UnitS3 => F e u.proj u.2) ∧
            (∀ (p : Complement k) (v : TangentSpace I₃ p),
              F e p.val (mfderiv I₃ I₃ (Subtype.val : Complement k → UnitS3) p v) = bEnd e p v) ∧
            ∀ (p : Source), ‖p.2‖ < δ → ∀ v : TangentSpace sourceModel p,
              F e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) ∧
        ∀ d : ImmersedDisk K,
          letI := (CompletionGeometryAssembly.geometryData d).ambientCharts
          letI := (CompletionGeometryAssembly.geometryData d).ambientManifold
          letI := (CompletionGeometryAssembly.geometryData d).surfaceCharts
          letI := (CompletionGeometryAssembly.geometryData d).surfaceManifold
          ∃ b : (s : Completion.Surface d) → TangentSpace (𝓡 2) s →L[ℝ] ℝ,
            ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
              (fun z : TangentBundle (𝓡 2) (Completion.Surface d) => b z.proj z.2) ∧
            (∀ e (p : Circle × Completion.EndTime)
                (v : TangentSpace Completion.surfaceEndModel (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d))),
              b (CompletionNormalMetricSeam.seamSurface d e (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d)))
                (mfderiv Completion.surfaceEndModel (𝓡 2)
                  (CompletionNormalMetricSeam.seamSurface d e) (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d)) v) =
                β e p.1 v.1) ∧
            (∀ s ∉ CompletionNormalMetricSeam.seamDomain d, b s = 0) ∧
            (∃ (Ω : ∀ q : Completion.Surface d,
                  TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
                (N : ProperSourceTwoForm d),
              readsActualCurvature d Ω N ∧ ProperSourceFormIntegrable d N ∧
              (
              let A : (p : PuncturedSource d) → TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ :=
                fun p => (b (Completion.surfaceCore d p)).comp
                  (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p)
              let Db := properSourceIntrinsicExteriorDerivative d A
              let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
                (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
              let flux := fun p : PuncturedSource d =>
                properSourceFormRatio d p (Db p) - x.val * properSourceFormRatio d p (N p)
              (∀ (e : Bool) (θ : ℝ), properSourceIntrinsicBoundaryCovectorDensity d A e θ = period e θ) ∧
              Integrable flux (properSourceAreaMeasure d) ∧
              (∫ p, flux p ∂properSourceAreaMeasure d) =
                (∫ θ in Icc (-Real.pi) Real.pi, period true θ) -
                (∫ θ in Icc (-Real.pi) Real.pi, period false θ) -
                x.val * properSourceIntrinsicIntegral d N ∧
                (∫ p, flux p ∂properSourceAreaMeasure d) =
                  -(x.val * (2 * Real.pi)) * (correctionInteger m : ℝ) -
                    x.val * properSourceIntrinsicIntegral d N) ∧
              ∃ (τ : Completion.Surface d → ℝ)
                (b' : (s : Completion.Surface d) → TangentSpace IS s →L[ℝ] ℝ),
                ContMDiff IS 𝓘(ℝ, ℝ) ∞ τ ∧ (∀ s, τ s ∈ Set.Icc (0 : ℝ) 1) ∧
                (∀ᶠ s in 𝓝ˢ (CompletionNormalMetricSeam.closedEnds d), τ s = 1) ∧
                (∀ᶠ s in 𝓝ˢ (CompletionNormalMetricSeam.seamDomain d)ᶜ, τ s = 0) ∧
                closure {s | τ s ≠ 0} ⊆ CompletionNormalMetricSeam.seamDomain d ∧
                (∀ s, b' s = τ s • b s) ∧
                ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
                  (fun z : TangentBundle IS (Completion.Surface d) => b' z.proj z.2) ∧
                (∀ s ∈ CompletionNormalMetricSeam.closedEnds d, b' s = b s) ∧
                (∀ e (p : Circle × Completion.EndTime) (v : TangentSpace IE (p.1, seamClock d p.2)),
                  b' (seam d e (p.1, seamClock d p.2))
                    (mfderiv IE IS (seam d e) (p.1, seamClock d p.2) v) = β e p.1 v.1) ∧
                (
                let A : (p : PuncturedSource d) → TangentSpace IC p →L[ℝ] ℝ :=
                  fun p => (b' (Completion.surfaceCore d p)).comp
                    (mfderiv IC IS (Completion.surfaceCore d) p)
                let Db := properSourceIntrinsicExteriorDerivative d A
                let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
                  (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
                let flux := fun p : PuncturedSource d =>
                  properSourceFormRatio d p (Db p) - x.val * properSourceFormRatio d p (N p)
                (∀ (e : Bool) (θ : ℝ), properSourceIntrinsicBoundaryCovectorDensity d A e θ = period e θ) ∧
                Integrable flux (properSourceAreaMeasure d) ∧
                (∫ p, flux p ∂properSourceAreaMeasure d) =
                  (∫ θ in Icc (-Real.pi) Real.pi, period true θ) -
                  (∫ θ in Icc (-Real.pi) Real.pi, period false θ) -
                  x.val * properSourceIntrinsicIntegral d N ∧
                  (∫ p, flux p ∂properSourceAreaMeasure d) =
                    -(x.val * (2 * Real.pi)) * (correctionInteger m : ℝ) -
                      x.val * properSourceIntrinsicIntegral d N) ∧
            ∃ A : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
              ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
                (fun z : TangentBundle IA (Completion.Ambient d) => A z.proj z.2) ∧
              (∀ e (p : UnitS3 × Completion.PositiveTime) (v : TangentSpace Completion.ambientEndModel p),
                A (ASDGeometry.openEndMap (d := d) e p)
                  (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
                    F e p.1 v.1) ∧
              (∀ e (p : UnitS3 × Completion.PositiveTime)
                  (hp : ASDGeometry.openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
                  (v : TangentSpace Completion.ambientEndModel p),
                let q := ASDGeometry.endBoundaryPoint (G₀ d) e p hp
                let w := ASDGeometry.endSpatialVector (G₀ d) e p hp v
                A (ASDGeometry.openEndMap (d := d) e p)
                  (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v)
                    - x.val * η e q w = ((bd e).val q w 0 0).im) ∧
              (∀ e (p : Source) (t : Completion.EndTime), ‖p.2‖ < δ →
                let z := (p, seamClock d t)
                ∀ v : TangentSpace IT z,
                  A (actualSeamTubeMap d e z) (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                    b (seam d e (p.1, seamClock d t))
                      (mfderiv IE IS (seam d e) (p.1,seamClock d t) (v.1.1,v.2))) ∧
              ∃ (A' : (q : Completion.Ambient d) → TangentSpace IA q →L[ℝ] ℝ)
                  (V : Bool → Set (Completion.Ambient d))
                  (P : Bool → Completion.Ambient d → Completion.Surface d)
                  (W : Set (Completion.Ambient d)) (ε : ℝ),
                ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
                  (fun z : TangentBundle IA (Completion.Ambient d) => A' z.proj z.2) ∧
                (∀ e (p : UnitS3 × Completion.PositiveTime),
                  A' (ASDGeometry.openEndMap (d := d) e p) = A (ASDGeometry.openEndMap (d := d) e p)) ∧
                IsOpen W ∧ Completion.surfaceMap d '' (CompletionNormalMetricSeam.seamDomain d)ᶜ ⊆ W ∧
                (∀ q ∈ W, A' q = 0) ∧
                0 < ε ∧ ε < globalCollarWidth d ∧
                range (Completion.surfaceMap d) ⊆ V true ∪ V false ∪ W ∧
                (∀ s ∈ closure {s | τ s ≠ 0},
                  ∃ e, Completion.surfaceMap d s ∈ V e ∧ P e (Completion.surfaceMap d s) = s) ∧
                (∀ s, (∃ e, Completion.surfaceMap d s ∈ V e ∧ P e (Completion.surfaceMap d s) = s) ∨
                  (Completion.surfaceMap d s ∈ W ∧ ∀ᶠ y in 𝓝 s, b' y = 0)) ∧
                Disjoint (V true) (V false) ∧
                ∀ e, IsOpen (V e) ∧ ContMDiffOn IA IS ∞ (P e) (V e) ∧
                  (∀ q ∈ V e, A' q = (b' (P e q)).comp (mfderiv IA IS (P e) q)) ∧
                  (∀ z : Source × Completion.SeamTime d, ‖z.1.2‖ ≤ δ / 2 → -ε < z.2.val →
                    actualSeamTubeMap d e z ∈ V e) ∧
                  (∀ z : Source × Completion.SeamTime d, ‖z.1.2‖ < δ →
                    actualSeamTubeMap d e z ∈ V e →
                    P e (actualSeamTubeMap d e z) = seam d e (z.1.1,z.2) ∧
                    ∀ v : TangentSpace IT z,
                      A' (actualSeamTubeMap d e z) (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                        b' (seam d e (z.1.1,z.2))
                          (mfderiv IE IS (seam d e) (z.1.1,z.2) (v.1.1,v.2)))) ∧
            (∃ (U : Bool → Set (Completion.Ambient d))
              (projTube : Bool → Completion.Ambient d → Completion.Surface d)
              (A : (p : Completion.Ambient d) → TangentSpace (𝓡 4) p →L[ℝ] ℝ),
              (∀ e, IsOpen (U e)) ∧ Disjoint (U true) (U false) ∧
              ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
                (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) => A z.proj z.2) ∧
              (∀ (e : Bool) (p : Source) (t : Completion.EndTime), ‖p.2‖ ≤ r e →
                let z := (p, seamClock d t)
                let q := actualSeamTubeMap d e z
                q ∈ U e ∧ projTube e q = seam d e (z.1.1, z.2) ∧
                ∀ (v : TangentSpace IT z),
                  A q (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                    b (seam d e (z.1.1, z.2))
                      (mfderiv IE IS (seam d e) (z.1.1, z.2) (v.1.1, v.2))) ∧
              (∀ e, ContMDiffOn (𝓡 4) (𝓡 2) ∞ (projTube e) (U e) ∧
                ∀ p ∈ U e, A p = (b (projTube e p)).comp (mfderiv (𝓡 4) (𝓡 2) (projTube e) p)) ∧
              ActualOrientedCollarRows d x.val bd β r U projTube A ∧
              ∀ (e : Bool) (p : nativeTubeSourceOpen (ASDGeometry.endKnot (K := K) e)),
                ‖p.1.2‖ < r e → ∀ (v : TangentSpace sourceModel p) (t : Completion.EndTime) (a : ℝ),
                let k := ASDGeometry.endKnot (K := K) e
                let z : Source × Completion.SeamTime d := ((p : Source), seamClock d t)
                let w := nativeTubeSourceDerivativeEquiv k p v
                (fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z ∈ U e ∧
                projTube e ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z) = CompletionNormalMetricSeam.seamSurface d e (p.1.1, seamClock d t) ∧
                A ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z)
                  (mfderiv (sourceModel.prod 𝓘(ℝ, ℝ)) (𝓡 4) ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2)) z (w, a)) =
                    (nativeTubeMatrixPullback k (bd e).val p v 0 0).im +
                      x.val * sourceAngularForm (p : Source) w) ∧
            ∀ S : ASDSetup.Raw.{u} d ν x.val, S.boundary = bd → S.GeometryConditions →
              ∀ s : Completion.Surface d,
                let C := S.metricData.normalCharts s
                ∃ α : Model 4 → Model 4 →L[ℝ] ℝ,
                  ContDiff ℝ ∞ α ∧
                  (∀ z v, α z v = S.metricData.normalConnections s (ASDGeometry.baseCoordinates z)
                    (ASDGeometry.baseCoordinates v)) ∧
                  ∀ (z : Model 4) (hz : z ∈ C.chart.source)
                    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
                    let q := ASDGeometry.normalChartPoint S.completion C z hz hn
                    (∀ v, S.angularForm q (ASDGeometry.normalChartVector S.completion C z hz hn v) =
                      S.cutoff (ASDGeometry.normalRadius z) * (ASDGeometry.angularCoefficient z v + α z v)) ∧
                    (S.cutoff (ASDGeometry.normalRadius z) = 1 →
                      ∀ (b₀ : ℝ) (v : Model 4),
                        (b₀ + x.val * α z v) -
                          x.val * S.angularForm q (ASDGeometry.normalChartVector S.completion C z hz hn v) =
                          b₀ - x.val * ASDGeometry.angularCoefficient z v) := one_whole_end_extension_retains_both_rim_periods_and_their_exact_signed_flux.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneHorizontalExtensionHasItsExactSignedRealFlux
