import KnotHolonomy.ProofExecution20261113.OriginalSeamSupportedSurfaceFormKeepsTheSameSignedFlux
import KnotHolonomy.ProofExecution20261113.OriginalTheAmbientBaselineRestrictsToItsActualSurfaceLongitudes
import KnotHolonomy.Family.DoubleTwistCanonicalPeripheral

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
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
open KnotHolonomy.Family.DoubleTwistCanonicalPeripheral

local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "IC" => 𝓡∂ 2
local notation "IS" => 𝓡 2
local notation "IE" => Completion.surfaceEndModel
local notation "seam" => CompletionNormalMetricSeam.seamSurface
local notation "IA" => 𝓡 4
local notation "I₃" => 𝓡 3

namespace KnotHolonomy.ProofExecution20261113.OriginalTheUncutSurfaceBaselineHasItsExactSignedSourceFlux

open OriginalTheAmbientBaselineRestrictsToItsActualSurfaceLongitudes
open private pullback_is_smooth the_actual_rim_density_reads_the_chosen_beta from
  KnotHolonomy.ProofExecution20261113.OriginalOneCollaredBaselineHasItsSignedIntrinsicSurfaceFlux

/-- Read both boundary velocities on the unmodified surface form. The
surface and its core use different models, so the covector passed to
intrinsic Stokes is the pullback by the core inclusion. -/
private theorem read_the_core {K : Representative} (d : ImmersedDisk K)
    (β : Bool → LongitudeForm) :
    let G := G₀ d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ∀ b : (s : Completion.Surface d) → TangentSpace IS s →L[ℝ] ℝ,
    ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IS (Completion.Surface d) => b z.proj z.2) →
    (∀ e (p : Circle × Completion.EndTime) (v : TangentSpace IE (p.1, seamClock d p.2)),
      b (seam d e (p.1, seamClock d p.2))
        (mfderiv IE IS (seam d e) (p.1, seamClock d p.2) v) = β e p.1 v.1) →
    let A : (p : PuncturedSource d) → TangentSpace IC p →L[ℝ] ℝ :=
      fun p => (b (Completion.surfaceCore d p)).comp
        (mfderiv IC IS (Completion.surfaceCore d) p)
    let Db := properSourceIntrinsicExteriorDerivative d A
    let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
    (∀ (e : Bool) (θ : ℝ), properSourceIntrinsicBoundaryCovectorDensity d A e θ = period e θ) ∧
    (∀ e, IntegrableOn (period e) (Icc (-Real.pi) Real.pi) volume) ∧
    ProperSourceFormIntegrable d Db ∧
    properSourceIntrinsicIntegral d Db =
      (∫ θ in Icc (-Real.pi) Real.pi, period true θ) -
      (∫ θ in Icc (-Real.pi) Real.pi, period false θ) := by
  intro G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  let _ := G.surfaceT2
  let _ := G.surfaceSecondCountable
  intro b hb hr A Db period
  have hEval := pullback_is_smooth d b hb
  have hSection := tangentForm_section_contMDiff_of_evaluation IC A hEval
  obtain ⟨hDb, hout, hin, hStokes⟩ :=
    native_proper_source_current_reference_intrinsic_covector_stokes d A hSection
  have hdensity (e : Bool) (θ : ℝ) :
      properSourceIntrinsicBoundaryCovectorDensity d A e θ = period e θ :=
    the_actual_rim_density_reads_the_chosen_beta d β b hr e θ
  have hfun (e : Bool) : properSourceIntrinsicBoundaryCovectorDensity d A e = period e :=
    funext (hdensity e)
  refine ⟨hdensity, ?_, hDb, ?_⟩
  · intro e
    rw [← hfun e]
    cases e
    · exact hin
    · exact hout
  · rw [hStokes, hfun true, hfun false]

/-- Evaluate the two forms on the same ordered inclusion frame. In
particular the sign of the reference area is shared by the two terms. -/
private theorem ratio_difference {K : Representative} (d : ImmersedDisk K)
    (Db N : ProperSourceTwoForm d) (omegaReal : ℝ) (p : PuncturedSource d) :
    properSourceFormRatio d p (Db p - omegaReal • N p) =
      properSourceFormRatio d p (Db p) - omegaReal * properSourceFormRatio d p (N p) := by
  simp only [properSourceFormRatio_inclusion_coefficient]
  rfl

/-- Integrability is checked before forming the difference of integrals.
This also gives the formula for the actual alternating two-form. -/
private theorem integrate_difference {K : Representative} (d : ImmersedDisk K)
    (Db N : ProperSourceTwoForm d) (omegaReal : ℝ)
    (hDb : ProperSourceFormIntegrable d Db)
    (hN : ProperSourceFormIntegrable d N) :
    let D : ProperSourceTwoForm d := fun p => Db p - omegaReal • N p
    let flux := fun p : PuncturedSource d =>
      properSourceFormRatio d p (Db p) - omegaReal * properSourceFormRatio d p (N p)
    (∀ p, properSourceFormRatio d p (D p) = flux p) ∧
    Integrable flux (properSourceAreaMeasure d) ∧
    ProperSourceFormIntegrable d D ∧
    (∫ p, flux p ∂properSourceAreaMeasure d) =
      properSourceIntrinsicIntegral d Db - omegaReal * properSourceIntrinsicIntegral d N ∧
    properSourceIntrinsicIntegral d D =
      properSourceIntrinsicIntegral d Db - omegaReal * properSourceIntrinsicIntegral d N := by
  intro D flux
  let μ := properSourceAreaMeasure d
  let f := fun p : PuncturedSource d => properSourceFormRatio d p (Db p)
  let g := fun p : PuncturedSource d => properSourceFormRatio d p (N p)
  have hf : Integrable f μ := hDb
  have hg : Integrable g μ := hN
  have hratio (p : PuncturedSource d) : properSourceFormRatio d p (D p) = flux p :=
    ratio_difference d Db N omegaReal p
  have heq : (fun p : PuncturedSource d => properSourceFormRatio d p (D p)) = flux :=
    funext hratio
  have hflux : Integrable flux μ := hf.sub (hg.const_mul omegaReal)
  have hi : (∫ p, flux p ∂μ) =
      properSourceIntrinsicIntegral d Db - omegaReal * properSourceIntrinsicIntegral d N := by
    change (∫ p, (f p - omegaReal * g p) ∂μ) = _
    rw [integral_sub hf (hg.const_mul omegaReal), integral_const_mul]
    rfl
  refine ⟨hratio, hflux, ?_, hi, ?_⟩
  · change Integrable (fun p => properSourceFormRatio d p (D p)) μ
    rw [heq]
    exact hflux
  · unfold properSourceIntrinsicIntegral
    rw [heq]
    exact hi

/-- Recover the integer contribution after dividing by the full weighted
circle period. The zero weight case is excluded only in this step. -/
private theorem normalized_flux (omegaReal n c : ℝ) (hω : omegaReal ≠ 0) :
    (-(omegaReal * (2 * Real.pi)) * c - omegaReal * n) / (omegaReal * (2 * Real.pi)) =
      -c - n / (2 * Real.pi) := by
  have hπ : 2 * Real.pi ≠ 0 := ne_of_gt (by positivity)
  have hw : omegaReal * (2 * Real.pi) ≠ 0 := mul_ne_zero hω hπ
  apply (div_eq_iff hw).mpr
  have hcancel : n / (2 * Real.pi) * (2 * Real.pi) = n :=
    div_mul_cancel₀ n hπ
  calc
    _ = -(omegaReal * (2 * Real.pi)) * c - omegaReal * (n / (2 * Real.pi) * (2 * Real.pi)) := by
      rw [hcancel]
    _ = _ := by ring

/-- The relative flux vanishes exactly at the prescribed normal integral
when the weight is nonzero. The forward implication of cancellation also
works at zero weight. -/
private theorem cancellation (omegaReal n c : ℝ) :
    let y := -(omegaReal * (2 * Real.pi)) * c - omegaReal * n
    (n = -(2 * Real.pi) * c → y = 0) ∧
    (omegaReal ≠ 0 → y = 0 → n = -(2 * Real.pi) * c) := by
  intro y
  have h : y = omegaReal * (-(2 * Real.pi) * c - n) := by
    unfold y
    ring
  constructor
  · intro hn
    rw [h, hn, sub_self, mul_zero]
  · intro hω hy
    rw [h] at hy
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hω)).symm

/-- Intrinsic Stokes for the literal ambient restriction with arbitrary
integrable normal two-form. The two signed periods enter only in the last
specialization. -/
theorem the_uncut_surface_baseline_has_its_exact_signed_source_flux :
∀ {K : Representative} (d : ImmersedDisk K)
    (β : Bool → LongitudeForm) (ρ : ℝ)
    (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
    let G := G₀ d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ∀ b₀ : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
    0 < ρ →
    (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2)) →
    (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
      ∀ p : Source, ‖p.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel p,
        Fs e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IA (Completion.Ambient d) => b₀ z.proj z.2) →
    (∀ e (p : UnitS3 × Completion.PositiveTime)
        (v : TangentSpace Completion.ambientEndModel p),
      b₀ (ASDGeometry.openEndMap (d := d) e p)
        (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
          Fs e p.1 v.1) →
    let b := fun s : Completion.Surface d =>
      (b₀ (Completion.surfaceMap d s)).comp (mfderiv IS IA (Completion.surfaceMap d) s)
    let A : (p : PuncturedSource d) → TangentSpace IC p →L[ℝ] ℝ :=
      fun p => (b (Completion.surfaceCore d p)).comp
        (mfderiv IC IS (Completion.surfaceCore d) p)
    let Db := properSourceIntrinsicExteriorDerivative d A
    let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
    let P := fun e : Bool => ∫ θ in Icc (-Real.pi) Real.pi, period e θ
    ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IS (Completion.Surface d) => b z.proj z.2) ∧
    (∀ e (p : Circle × Completion.EndTime) (v : TangentSpace IE (p.1, seamClock d p.2)),
      b (seam d e (p.1, seamClock d p.2))
        (mfderiv IE IS (seam d e) (p.1, seamClock d p.2) v) = β e p.1 v.1) ∧
    (∀ (e : Bool) (θ : ℝ), properSourceIntrinsicBoundaryCovectorDensity d A e θ = period e θ) ∧
    (∀ e, IntegrableOn (period e) (Icc (-Real.pi) Real.pi) volume) ∧
    ProperSourceFormIntegrable d Db ∧
    (∫ p, properSourceFormRatio d p (Db p) ∂properSourceAreaMeasure d) = P true - P false ∧
    ∀ (omegaReal : ℝ) (N : ProperSourceTwoForm d), ProperSourceFormIntegrable d N →
      let D : ProperSourceTwoForm d := fun p => Db p - omegaReal • N p
      let flux := fun p : PuncturedSource d =>
        properSourceFormRatio d p (Db p) - omegaReal * properSourceFormRatio d p (N p)
      (∀ p, properSourceFormRatio d p (D p) = flux p) ∧
      Integrable flux (properSourceAreaMeasure d) ∧
      ProperSourceFormIntegrable d D ∧
      (∫ p, flux p ∂properSourceAreaMeasure d) =
        P true - P false - omegaReal * properSourceIntrinsicIntegral d N ∧
      properSourceIntrinsicIntegral d D =
        P true - P false - omegaReal * properSourceIntrinsicIntegral d N ∧
      (∀ N' : ProperSourceTwoForm d, ProperSourceFormIntegrable d N' →
        let D' : ProperSourceTwoForm d := fun p => Db p - omegaReal • N' p
        properSourceIntrinsicIntegral d D' - properSourceIntrinsicIntegral d D =
          omegaReal * (properSourceIntrinsicIntegral d N - properSourceIntrinsicIntegral d N')) ∧
      ∀ m : ℕ, P true = -(omegaReal * (2 * Real.pi)) * (correctionInteger m : ℝ) →
        P false = 0 →
        properSourceIntrinsicIntegral d Db = -(omegaReal * (2 * Real.pi)) * (correctionInteger m : ℝ) ∧
        (∫ p, flux p ∂properSourceAreaMeasure d) =
          -(omegaReal * (2 * Real.pi)) * (correctionInteger m : ℝ) - omegaReal * properSourceIntrinsicIntegral d N ∧
        properSourceIntrinsicIntegral d D =
          -(omegaReal * (2 * Real.pi)) * (correctionInteger m : ℝ) - omegaReal * properSourceIntrinsicIntegral d N ∧
        (omegaReal ≠ 0 →
          properSourceIntrinsicIntegral d D / (omegaReal * (2 * Real.pi)) =
            -(correctionInteger m : ℝ) - properSourceIntrinsicIntegral d N / (2 * Real.pi)) ∧
        (properSourceIntrinsicIntegral d N = -(2 * Real.pi) * (correctionInteger m : ℝ) →
          properSourceIntrinsicIntegral d D = 0) ∧
        (omegaReal ≠ 0 → properSourceIntrinsicIntegral d D = 0 →
          properSourceIntrinsicIntegral d N = -(2 * Real.pi) * (correctionInteger m : ℝ)) := by
  intro K d β ρ Fs G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  intro b₀ hρ hβ hFs hb₀ hend b A Db period P
  obtain ⟨hb, _, _, _, hr⟩ :=
    the_ambient_baseline_restricts_to_its_actual_surface_longitudes d β ρ Fs b₀
      hρ hβ hFs hb₀ hend
  obtain ⟨hdensity, hperiod, hDb, hStokes⟩ := read_the_core d β b hb hr
  have htotal : properSourceIntrinsicIntegral d Db = P true - P false := hStokes
  refine ⟨hb, hr, hdensity, hperiod, hDb, htotal, ?_⟩
  intro omegaReal N hN D flux
  obtain ⟨hratio, hflux, hD, hi, hactual⟩ := integrate_difference d Db N omegaReal hDb hN
  have hscalar : (∫ p, flux p ∂properSourceAreaMeasure d) =
      P true - P false - omegaReal * properSourceIntrinsicIntegral d N := by
    rw [← htotal]
    exact hi
  have hform : properSourceIntrinsicIntegral d D =
      P true - P false - omegaReal * properSourceIntrinsicIntegral d N := by
    rw [← htotal]
    exact hactual
  refine ⟨hratio, hflux, hD, hscalar, hform, ?_, ?_⟩
  · intro N' hN' D'
    obtain ⟨_, _, _, _, hactual'⟩ := integrate_difference d Db N' omegaReal hDb hN'
    have hform' : properSourceIntrinsicIntegral d D' =
        properSourceIntrinsicIntegral d Db - omegaReal * properSourceIntrinsicIntegral d N' := hactual'
    rw [hform', hform, htotal]
    ring
  · intro m hout hin
    have hsigned : properSourceIntrinsicIntegral d Db =
        -(omegaReal * (2 * Real.pi)) * (correctionInteger m : ℝ) := by
      rw [htotal, hout, hin, sub_zero]
    have hsignedFlux : (∫ p, flux p ∂properSourceAreaMeasure d) =
        -(omegaReal * (2 * Real.pi)) * (correctionInteger m : ℝ) -
          omegaReal * properSourceIntrinsicIntegral d N := by
      rw [hscalar, hout, hin, sub_zero]
    have hsignedForm : properSourceIntrinsicIntegral d D =
        -(omegaReal * (2 * Real.pi)) * (correctionInteger m : ℝ) -
          omegaReal * properSourceIntrinsicIntegral d N := by
      rw [hform, hout, hin, sub_zero]
    refine ⟨hsigned, hsignedFlux, hsignedForm, ?_, ?_⟩
    · intro hω
      rw [hsignedForm]
      exact normalized_flux omegaReal (properSourceIntrinsicIntegral d N) (correctionInteger m : ℝ) hω
    rw [hsignedForm]
    exact cancellation omegaReal (properSourceIntrinsicIntegral d N) (correctionInteger m : ℝ)

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K)
    (β : Bool → LongitudeForm) (ρ : ℝ)
    (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
    let G := G₀ d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ∀ b₀ : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
    0 < ρ →
    (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2)) →
    (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
      ∀ p : Source, ‖p.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel p,
        Fs e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IA (Completion.Ambient d) => b₀ z.proj z.2) →
    (∀ e (p : UnitS3 × Completion.PositiveTime)
        (v : TangentSpace Completion.ambientEndModel p),
      b₀ (ASDGeometry.openEndMap (d := d) e p)
        (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
          Fs e p.1 v.1) →
    let b := fun s : Completion.Surface d =>
      (b₀ (Completion.surfaceMap d s)).comp (mfderiv IS IA (Completion.surfaceMap d) s)
    let A : (p : PuncturedSource d) → TangentSpace IC p →L[ℝ] ℝ :=
      fun p => (b (Completion.surfaceCore d p)).comp
        (mfderiv IC IS (Completion.surfaceCore d) p)
    let Db := properSourceIntrinsicExteriorDerivative d A
    let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
    let P := fun e : Bool => ∫ θ in Icc (-Real.pi) Real.pi, period e θ
    ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IS (Completion.Surface d) => b z.proj z.2) ∧
    (∀ e (p : Circle × Completion.EndTime) (v : TangentSpace IE (p.1, seamClock d p.2)),
      b (seam d e (p.1, seamClock d p.2))
        (mfderiv IE IS (seam d e) (p.1, seamClock d p.2) v) = β e p.1 v.1) ∧
    (∀ (e : Bool) (θ : ℝ), properSourceIntrinsicBoundaryCovectorDensity d A e θ = period e θ) ∧
    (∀ e, IntegrableOn (period e) (Icc (-Real.pi) Real.pi) volume) ∧
    ProperSourceFormIntegrable d Db ∧
    (∫ p, properSourceFormRatio d p (Db p) ∂properSourceAreaMeasure d) = P true - P false ∧
    ∀ (omegaReal : ℝ) (N : ProperSourceTwoForm d), ProperSourceFormIntegrable d N →
      let D : ProperSourceTwoForm d := fun p => Db p - omegaReal • N p
      let flux := fun p : PuncturedSource d =>
        properSourceFormRatio d p (Db p) - omegaReal * properSourceFormRatio d p (N p)
      (∀ p, properSourceFormRatio d p (D p) = flux p) ∧
      Integrable flux (properSourceAreaMeasure d) ∧
      ProperSourceFormIntegrable d D ∧
      (∫ p, flux p ∂properSourceAreaMeasure d) =
        P true - P false - omegaReal * properSourceIntrinsicIntegral d N ∧
      properSourceIntrinsicIntegral d D =
        P true - P false - omegaReal * properSourceIntrinsicIntegral d N ∧
      (∀ N' : ProperSourceTwoForm d, ProperSourceFormIntegrable d N' →
        let D' : ProperSourceTwoForm d := fun p => Db p - omegaReal • N' p
        properSourceIntrinsicIntegral d D' - properSourceIntrinsicIntegral d D =
          omegaReal * (properSourceIntrinsicIntegral d N - properSourceIntrinsicIntegral d N')) ∧
      ∀ m : ℕ, P true = -(omegaReal * (2 * Real.pi)) * (correctionInteger m : ℝ) →
        P false = 0 →
        properSourceIntrinsicIntegral d Db = -(omegaReal * (2 * Real.pi)) * (correctionInteger m : ℝ) ∧
        (∫ p, flux p ∂properSourceAreaMeasure d) =
          -(omegaReal * (2 * Real.pi)) * (correctionInteger m : ℝ) - omegaReal * properSourceIntrinsicIntegral d N ∧
        properSourceIntrinsicIntegral d D =
          -(omegaReal * (2 * Real.pi)) * (correctionInteger m : ℝ) - omegaReal * properSourceIntrinsicIntegral d N ∧
        (omegaReal ≠ 0 →
          properSourceIntrinsicIntegral d D / (omegaReal * (2 * Real.pi)) =
            -(correctionInteger m : ℝ) - properSourceIntrinsicIntegral d N / (2 * Real.pi)) ∧
        (properSourceIntrinsicIntegral d N = -(2 * Real.pi) * (correctionInteger m : ℝ) →
          properSourceIntrinsicIntegral d D = 0) ∧
        (omegaReal ≠ 0 → properSourceIntrinsicIntegral d D = 0 →
          properSourceIntrinsicIntegral d N = -(2 * Real.pi) * (correctionInteger m : ℝ)) := the_uncut_surface_baseline_has_its_exact_signed_source_flux

end KnotHolonomy.ProofExecution20261113.OriginalTheUncutSurfaceBaselineHasItsExactSignedSourceFlux
