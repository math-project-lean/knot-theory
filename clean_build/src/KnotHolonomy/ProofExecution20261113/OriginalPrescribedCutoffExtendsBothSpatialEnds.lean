import KnotHolonomy.ProofExecution20261113.OriginalSameBaselineMatchesBothEntireEnds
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
local notation "I₃" => 𝓡 3
local notation "I₁" => 𝓡 1
open KnotHolonomy.ProofExecution20261113.OriginalSameBaselineMatchesBothEntireEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalPrescribedCutoffExtendsBothSpatialEnds

open private cartan fixedEndAngular angular_smooth angular_pullback from
  KnotHolonomy.ProofExecution20261113.OriginalSameSignedSurfaceFluxHasItsOrientedEndCorrection

-- The norm need only be smooth on the punctured plane.
private theorem smooth_radial_cutoff (ρ : ℝ) (hρ : 0 < ρ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hone : ∀ t : ℝ, 0 ≤ t → t ≤ ρ / 2 → χ t = 1) :
    ContDiff ℝ ∞ (fun v : Model 2 => χ ‖v‖) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hv : v = 0
  · subst v
    have hball : Metric.ball (0 : Model 2) (ρ / 2) ∈ 𝓝 (0 : Model 2) :=
      Metric.ball_mem_nhds _ (half_pos hρ)
    apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hball] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact hone _ (norm_nonneg w) hw.le
  · exact hχ.contDiffAt.comp v (contDiffAt_norm ℝ hv)

-- Keep the coefficient of the actual boundary connection through the
-- transition annulus. Only the inner closed disk needs the normal form.
private theorem prescribed_correction_on_the_complements
    {K : Representative} (bd : ASDReference.BoundaryConnections (K := K)) (freq : ℝ)
    (β : Bool → LongitudeForm) (r : Bool → ℝ)
    (hr : ∀ e, 0 < r e ∧ r e ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val freq (β e) (r e))
    (ρ : ℝ) (hρ : 0 < ρ) (hlt : ∀ e, ρ < r e)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hone : ∀ t : ℝ, 0 ≤ t → t ≤ ρ / 2 → χ t = 1)
    (hzero : ∀ t : ℝ, ρ ≤ t → χ t = 0) :
    ∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
    ∃ η b : (p : Complement k) → TangentSpace I₃ p →L[ℝ] ℝ,
      ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
        (fun u : TangentBundle I₃ (Complement k) => η u.proj u.2) ∧
      ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
        (fun u : TangentBundle I₃ (Complement k) => b u.proj u.2) ∧
      (∀ p, p ∉ puncturedTube k → η p = 0) ∧
      (∀ p ∈ puncturedTube k, ρ ≤ ‖(tubeInverse k p).2‖ → η p = 0) ∧
      (∀ p v, b p v - freq * η p v = ((bd e).val p v 0 0).im) ∧
      ∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
        let w := nativeTubeSourceDerivativeEquiv k p v
        nativeTubeOneFormPullback k η p v = χ ‖p.1.2‖ * sourceAngularForm (p : Source) w ∧
        (‖p.1.2‖ ≤ ρ / 2 → nativeTubeOneFormPullback k b p v = β e p.1.1 w.1) := by
  have hs := smooth_radial_cutoff ρ hρ χ hχ hone
  intro e k
  let η := fixedEndAngular k χ
  let b := fun p => (cartan.comp ((bd e).val p)) + freq • η p
  have houter : ρ < outerRadius k :=
    ((hlt e).trans_le (hr e).2.1).trans (innerRadius_lt_outerRadius k)
  have hη := angular_smooth k χ hs (fun t ht => hzero t (houter.le.trans ht))
  refine ⟨η, b, hη, ?_, ?_, ?_, ?_, ?_⟩
  · exact (cartan.contMDiff.comp (bd e).property.2).add
      ((contMDiff_const (c := freq)).mul hη)
  · intro p hp
    simp [η, fixedEndAngular, hp]
  · intro p hp hlarge
    simp [η, fixedEndAngular, hp, hzero _ hlarge]
  · intro p v
    exact add_sub_cancel_right _ _
  · intro p v w
    have h := angular_pullback k χ p v
    refine ⟨h, ?_⟩
    intro hp
    have hrp : ‖p.1.2‖ < r e :=
      hp.trans_lt ((half_lt_self hρ).trans (hlt e))
    rw [hone _ (norm_nonneg _) hp, one_mul] at h
    change (nativeTubeMatrixPullback k (bd e).val p v 0 0).im +
      freq * nativeTubeOneFormPullback k (fixedEndAngular k χ) p v = _
    rw [h]
    exact the_native_collared_matrix_plus_its_own_angular_residue_reads_the_actual_longitude
      (bd e).val freq (β e) (r e) (hr e).2.2 p hrp v


-- The scale precedes the choice of cutoff. In particular it can be passed
-- directly to the construction on the ambient complement.
private theorem simultaneous_scale (r : Bool → ℝ) (hr : ∀ e, 0 < r e)
    (t : ℝ) (ht : 0 < t) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < min (r true) (r false) ∧ ρ ≤ t / 2 ∧ (∀ e, ρ < r e) := by
  let a := min (r true) (r false)
  have ha : 0 < a := lt_min (hr true) (hr false)
  let ρ := min (a / 2) (t / 2)
  have hp : 0 < ρ := lt_min (half_pos ha) (half_pos ht)
  have hlt : ρ < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  refine ⟨ρ, hp, hlt, min_le_right _ _, ?_⟩
  intro e
  cases e
  · exact hlt.trans_le (min_le_right _ _)
  · exact hlt.trans_le (min_le_left _ _)

-- Use the same extension on the sphere even at points outside the tube.
-- The inclusion differential remains in the formula for the tangent vector.
private theorem extension_outside_the_cutoff
    {k : Representative} (A : TangentMatrixForm (𝓡 3) (M := Complement k))
    (freq ρ : ℝ)
    (η b : (p : Complement k) → TangentSpace I₃ p →L[ℝ] ℝ)
    (F : (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ)
    (hoff : ∀ p, p ∉ puncturedTube k → η p = 0)
    (hlarge : ∀ p ∈ puncturedTube k, ρ ≤ ‖(tubeInverse k p).2‖ → η p = 0)
    (hc : ∀ p v, b p v - freq * η p v = (A p v 0 0).im)
    (hres : ∀ (p : Complement k) (v : TangentSpace I₃ p),
      F p.val (mfderiv I₃ I₃ (Subtype.val : Complement k → UnitS3) p v) = b p v) :
    ∀ p : Complement k, (p ∈ puncturedTube k → ρ ≤ ‖(tubeInverse k p).2‖) →
      η p = 0 ∧
      ∀ v : TangentSpace I₃ p,
        b p v = (A p v 0 0).im ∧
        F p.val (mfderiv I₃ I₃ (Subtype.val : Complement k → UnitS3) p v) =
          (A p v 0 0).im := by
  intro p hp
  have hz : η p = 0 := by
    by_cases h : p ∈ puncturedTube k
    · exact hlarge p h (hp h)
    · exact hoff p h
  refine ⟨hz, ?_⟩
  intro v
  have hb := hc p v
  rw [hz, show (0 : TangentSpace I₃ p →L[ℝ] ℝ) v = 0 from rfl, mul_zero, sub_zero] at hb
  exact ⟨hb, (hres p v).trans hb⟩

theorem prescribed_cutoff_extends_both_spatial_ends :
  ∀ {K : Representative} (bd : ASDReference.BoundaryConnections (K := K)) (freq : ℝ)
      (β : Bool → LongitudeForm) (r : Bool → ℝ),
    (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2) ∧
      0 < r e ∧ r e ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val freq (β e) (r e)) →
    (∀ t : ℝ, 0 < t → ∃ ρ : ℝ,
      0 < ρ ∧ ρ < min (r true) (r false) ∧ ρ ≤ t / 2 ∧ (∀ e, ρ < r e)) ∧
    ∀ ρ : ℝ, 0 < ρ → (∀ e, ρ < r e) →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ t : ℝ, 0 ≤ t → t ≤ ρ / 2 → χ t = 1) →
      (∀ t : ℝ, ρ ≤ t → χ t = 0) →
    ∃ (η bEnd : ∀ e : Bool, (p : Complement (ASDGeometry.endKnot (K := K) e)) →
        TangentSpace I₃ p →L[ℝ] ℝ)
      (F : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
      (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
        ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
          (fun u : TangentBundle I₃ (Complement k) => η e u.proj u.2) ∧
        ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
          (fun u : TangentBundle I₃ (Complement k) => bEnd e u.proj u.2) ∧
        (∀ p, p ∉ puncturedTube k → η e p = 0) ∧
        (∀ p v, bEnd e p v - freq * η e p v = ((bd e).val p v 0 0).im) ∧
        (∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
          let w := nativeTubeSourceDerivativeEquiv k p v
          nativeTubeOneFormPullback k (η e) p v = χ ‖p.1.2‖ * sourceAngularForm (p : Source) w ∧
          (‖p.1.2‖ ≤ ρ / 2 → nativeTubeOneFormPullback k (bEnd e) p v = β e p.1.1 w.1)) ∧
        ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
          (fun u : TangentBundle I₃ UnitS3 => F e u.proj u.2) ∧
        (∀ (p : Complement k) (v : TangentSpace I₃ p),
          F e p.val (mfderiv I₃ I₃ (Subtype.val : Complement k → UnitS3) p v) = bEnd e p v) ∧
        ∀ (p : Source), ‖p.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel p,
          F e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) ∧
      ∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
        (∀ p ∈ puncturedTube k, ρ ≤ ‖(tubeInverse k p).2‖ →
          η e p = 0 ∧ ∀ v : TangentSpace I₃ p,
            bEnd e p v = ((bd e).val p v 0 0).im) ∧
        (∀ p : Complement k, (p ∈ puncturedTube k → ρ ≤ ‖(tubeInverse k p).2‖) →
          η e p = 0 ∧
          ∀ v : TangentSpace I₃ p,
            bEnd e p v = ((bd e).val p v 0 0).im ∧
            F e p.val (mfderiv I₃ I₃ (Subtype.val : Complement k → UnitS3) p v) =
              ((bd e).val p v 0 0).im) ∧
        (∀ p : Complement k, η e p ≠ 0 →
          p ∈ puncturedTube k ∧ ‖(tubeInverse k p).2‖ < ρ) ∧
        ∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
          let w := nativeTubeSourceDerivativeEquiv k p v
          (ρ ≤ ‖p.1.2‖ →
            nativeTubeOneFormPullback k (η e) p v = 0 ∧
            nativeTubeOneFormPullback k (bEnd e) p v =
              (nativeTubeMatrixPullback k (bd e).val p v 0 0).im) ∧
          (‖p.1.2‖ < r e →
            nativeTubeOneFormPullback k (bEnd e) p v =
              β e p.1.1 w.1 + freq * (χ ‖p.1.2‖ - 1) * sourceAngularForm (p : Source) w) := by
  intro K bd freq β r hβ
  refine ⟨simultaneous_scale r (fun e => (hβ e).2.1), ?_⟩
  intro ρ hρ hlt χ hχ hone hzero
  have hc := prescribed_correction_on_the_complements bd freq β r
    (fun e => (hβ e).2) ρ hρ hlt χ hχ hone hzero
  choose η bEnd hη hbEnd hvan hlarge hB hrow using hc
  have hsmall (e : Bool) : ρ / 2 < tubeRadius (ASDGeometry.endKnot (K := K) e) := by
    have hr := ((hβ e).2.2.1.trans_lt (innerRadius_lt_outerRadius _)).trans
      (outerRadius_lt_tubeRadius _)
    exact ((half_lt_self hρ).trans (hlt e)).trans hr
  choose F hF hres hTube using fun e => extend_the_actual_spatial_end_across_its_knot
    (ASDGeometry.endKnot (K := K) e) (ρ / 2) (half_pos hρ) (hsmall e) (β e) (hβ e).1
    (bEnd e) (hbEnd e) (fun p v hp => (hrow e p v).2 hp)
  refine ⟨η, bEnd, F, ?_, ?_⟩
  · intro e
    exact ⟨hη e, hbEnd e, hvan e, hB e, hrow e, hF e, hres e, hTube e⟩
  intro e k
  have hout := extension_outside_the_cutoff (k := k) (bd e).val freq ρ
    (η e) (bEnd e) (F e) (hvan e) (hlarge e) (hB e) (hres e)
  refine ⟨?_, hout, ?_, ?_⟩
  · intro p _hp hρp
    have hz := hout p (fun _ => hρp)
    exact ⟨hz.1, fun v => (hz.2 v).1⟩
  · intro p hnonzero
    have hp : p ∈ puncturedTube k := by
      by_contra hnot
      exact hnonzero (hvan e p hnot)
    refine ⟨hp, ?_⟩
    by_contra hnot
    exact hnonzero (hlarge e p hp (le_of_not_gt hnot))
  intro p v w
  have hangular : nativeTubeOneFormPullback k (η e) p v =
      χ ‖p.1.2‖ * sourceAngularForm (p : Source) w :=
    (hrow e p v).1
  have hdiff :
      nativeTubeOneFormPullback k (bEnd e) p v -
        freq * nativeTubeOneFormPullback k (η e) p v =
          (nativeTubeMatrixPullback k (bd e).val p v 0 0).im := by
    exact hB e (nativeTubeParam k p)
      (mfderiv sourceModel I₃ (nativeTubeParam k) p v)
  constructor
  · intro hp
    rw [hzero _ hp, zero_mul] at hangular
    rw [hangular, mul_zero, sub_zero] at hdiff
    exact ⟨hangular, hdiff⟩
  · intro hp
    have hnative :=
      the_native_collared_matrix_plus_its_own_angular_residue_reads_the_actual_longitude
        (bd e).val freq (β e) (r e) (hβ e).2.2.2 p hp v
    rw [hangular] at hdiff
    change (nativeTubeMatrixPullback k (bd e).val p v 0 0).im +
      freq * sourceAngularForm (p : Source) w = β e p.1.1 w.1 at hnative
    rw [← hnative, ← hdiff]
    ring

end KnotHolonomy.ProofExecution20261113.OriginalPrescribedCutoffExtendsBothSpatialEnds
