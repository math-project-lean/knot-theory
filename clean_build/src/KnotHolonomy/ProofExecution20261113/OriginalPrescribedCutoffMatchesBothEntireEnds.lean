import KnotHolonomy.ProofExecution20261113.OriginalTheTwoNativeCollarLongitudesHaveTheirExactRealRimPeriods
import KnotHolonomy.ProofExecution20261113.OriginalPrescribedCutoffExtendsBothSpatialEnds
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
open KnotHolonomy.ProofExecution20261113.OriginalPrescribedCutoffExtendsBothSpatialEnds

open KnotHolonomy.ProofExecution20261113.OriginalTheTwoNativeCollarLongitudesHaveTheirExactRealRimPeriods
open KnotHolonomy.Family.DoubleTwistCanonicalPeripheral

namespace KnotHolonomy.ProofExecution20261113.OriginalPrescribedCutoffMatchesBothEntireEnds

universe u

open private spatial_invertible from
  KnotHolonomy.ProofExecution20261113.OriginalSameBaselineMatchesBothEntireEnds

private theorem diagonal_from_imaginary_entry (A : Matrix2) (a : ℝ)
    (hdiag : ∃ c : ℝ, A = c • BoundaryModel.generator)
    (h : a = (A 0 0).im) :
    A = a • BoundaryModel.generator := by
  obtain ⟨c, hc⟩ := hdiag
  rw [hc] at h ⊢
  change a = ((c : ℂ) * Complex.I).im at h
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
    Complex.I_re, mul_one, mul_zero, add_zero] at h
  rw [h]

-- The inverse tangent map used by endSpatialVector is the inverse of
-- the actual inclusion of the knot complement in the sphere.
private theorem spatial_value_on_open_end
    {K : Representative} (d : ImmersedDisk K)
    (e : Bool)
    (F : (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ)
    (bEnd : (q : Complement (ASDGeometry.endKnot (K := K) e)) → TangentSpace I₃ q →L[ℝ] ℝ)
    (hres : ∀ (q : Complement (ASDGeometry.endKnot (K := K) e)) (w : TangentSpace I₃ q),
      F q.val (mfderiv I₃ I₃
        (Subtype.val : Complement (ASDGeometry.endKnot (K := K) e) → UnitS3) q w) = bEnd q w) :
    letI := (G₀ d).ambientCharts
    letI := (G₀ d).ambientManifold
    ∀ (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
      (v : TangentSpace Completion.ambientEndModel p),
      let q := ASDGeometry.endBoundaryPoint (G₀ d) e p hp
      let w := ASDGeometry.endSpatialVector (G₀ d) e p hp v
      F p.1 v.1 = bEnd q w := by
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  intro p hp v q w
  have hi : mfderiv I₃ I₃
      (Subtype.val : Complement (ASDGeometry.endKnot (K := K) e) → UnitS3) q w = v.1 :=
    ((spatial_invertible q).inverse_apply_eq.mp rfl).symm
  have he := hres q w
  rw [hi] at he
  exact he

theorem the_same_baseline_matches_both_entire_ends_for_each_prescribed_cutoff :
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
        (∀ t : ℝ, 0 < t → ∃ ρ : ℝ,
          0 < ρ ∧ ρ < min (r true) (r false) ∧ ρ ≤ t / 2 ∧ (∀ e, ρ < r e)) ∧
        ∀ d : ImmersedDisk K,
        letI := (G₀ d).ambientCharts
        letI := (G₀ d).ambientManifold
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
            (∀ p v, bEnd e p v - x.val * η e p v = ((bd e).val p v 0 0).im) ∧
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
          (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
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
                  β e p.1.1 w.1 + x.val * (χ ‖p.1.2‖ - 1) * sourceAngularForm (p : Source) w)) ∧
          (∀ e (q : Complement (ASDGeometry.endKnot (K := K) e)) (w : TangentSpace I₃ q),
            (bd e).val q w = (bEnd e q w - x.val * η e q w) • BoundaryModel.generator) ∧
          ∃ b : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
            ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
              (fun z : TangentBundle IA (Completion.Ambient d) => b z.proj z.2) ∧
            (∀ e (p : UnitS3 × Completion.PositiveTime)
                (v : TangentSpace Completion.ambientEndModel p),
              b (ASDGeometry.openEndMap (d := d) e p)
                (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
                  F e p.1 v.1) ∧
            (∀ e (p : UnitS3 × Completion.PositiveTime)
                (hp : ASDGeometry.openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
                (v : TangentSpace Completion.ambientEndModel p),
              let q := ASDGeometry.endBoundaryPoint (G₀ d) e p hp
              let w := ASDGeometry.endSpatialVector (G₀ d) e p hp v
              let a := b (ASDGeometry.openEndMap (d := d) e p)
                (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v)
              a = bEnd e q w ∧
              a - x.val * η e q w = ((bd e).val q w 0 0).im ∧
              (bd e).val q w = (a - x.val * η e q w) • BoundaryModel.generator ∧
              ((q ∈ puncturedTube (ASDGeometry.endKnot (K := K) e) →
                  ρ ≤ ‖(tubeInverse (ASDGeometry.endKnot (K := K) e) q).2‖) →
                η e q = 0 ∧ a = ((bd e).val q w 0 0).im ∧
                (bd e).val q w = a • BoundaryModel.generator)) ∧
            (∀ e (p : Source) (t : Completion.EndTime),
              let z := (p, seamClock d t)
              ∀ v : TangentSpace IT z,
                b (actualSeamTubeMap d e z) (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                  F e (tubeMap (ASDGeometry.endKnot (K := K) e) p)
                    (mfderiv sourceModel I₃ (tubeMap (ASDGeometry.endKnot (K := K) e)) p v.1)) ∧
            ∀ e (p : Source) (t : Completion.EndTime), ‖p.2‖ < ρ / 2 →
              let z := (p, seamClock d t)
              ∀ v : TangentSpace IT z,
                b (actualSeamTubeMap d e z) (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                  β e p.1 v.1.1 := by
  intro m hm x hx ν ell hν hc K
  obtain ⟨B, hR, hN, hdiag, hI, hflat, β, r, hβ, _hOld⟩ :=
    the_same_signed_baseline_has_one_smooth_ambient_extension_matching_both_entire_ends.{u}
      m hm x hx ν ell hν hc
  let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
  have hout : NativeCollarNormalForm K (referenceB m hm x.val).form x.val (β true) (r true) := by
    rw [← hR]
    exact (hβ true).2.2.2
  obtain ⟨hp,hz⟩ :=
    the_two_actual_native_collar_forms_have_the_signed_reference_and_zero_incoming_periods
      m hm x hx ν ell hν hc (B false).val.val β r (fun e => (hβ e).2.1)
      hout (hβ false).2.2.2 hI
  obtain ⟨hscale, hspatial⟩ :=
    prescribed_cutoff_extends_both_spatial_ends bd x.val β r hβ
  refine ⟨B, hR, hN, hdiag, hI, hflat, β, r, hβ, hp, hz, hscale, ?_⟩
  intro d
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  intro ρ hρ hlt χ hχ hone hzero
  obtain ⟨η, bEnd, F, hs, haway⟩ := hspatial ρ hρ hlt χ hχ hone hzero
  have hF := fun e => (hs e).2.2.2.2.2.1
  have hres := fun e => (hs e).2.2.2.2.2.2.1
  have hTube := fun e => (hs e).2.2.2.2.2.2.2
  have hB := fun e => (hs e).2.2.2.1
  have hmatrix (e : Bool) (q : Complement (ASDGeometry.endKnot (K := K) e))
      (w : TangentSpace I₃ q) :
      (bd e).val q w = (bEnd e q w - x.val * η e q w) • BoundaryModel.generator :=
    diagonal_from_imaginary_entry _ _ (hdiag e q w) (hB e q w)
  obtain ⟨b, hb, hfull, hseam⟩ := extend_spatial_forms_to_both_whole_ends d F hF
  refine ⟨η, bEnd, F, hs, haway, hmatrix, b, hb, hfull, ?_, hseam, ?_⟩
  · intro e p hp v q w a
    have ha : a = bEnd e q w :=
      (hfull e p v).trans (spatial_value_on_open_end d e (F e) (bEnd e) (hres e) p hp v)
    refine ⟨ha, ?_⟩
    rw [ha]
    refine ⟨hB e q w, hmatrix e q w, ?_⟩
    intro houtside
    obtain ⟨hzeroη, hfree⟩ := (haway e).2.1 q houtside
    have hcoeff := (hfree w).1
    exact ⟨hzeroη, hcoeff, diagonal_from_imaginary_entry _ _ (hdiag e q w) hcoeff⟩
  · intro e p t hp z v
    exact (hseam e p t v).trans (hTube e p hp v.1)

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
        (∀ t : ℝ, 0 < t → ∃ ρ : ℝ,
          0 < ρ ∧ ρ < min (r true) (r false) ∧ ρ ≤ t / 2 ∧ (∀ e, ρ < r e)) ∧
        ∀ d : ImmersedDisk K,
        letI := (G₀ d).ambientCharts
        letI := (G₀ d).ambientManifold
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
            (∀ p v, bEnd e p v - x.val * η e p v = ((bd e).val p v 0 0).im) ∧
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
          (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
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
                  β e p.1.1 w.1 + x.val * (χ ‖p.1.2‖ - 1) * sourceAngularForm (p : Source) w)) ∧
          (∀ e (q : Complement (ASDGeometry.endKnot (K := K) e)) (w : TangentSpace I₃ q),
            (bd e).val q w = (bEnd e q w - x.val * η e q w) • BoundaryModel.generator) ∧
          ∃ b : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
            ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
              (fun z : TangentBundle IA (Completion.Ambient d) => b z.proj z.2) ∧
            (∀ e (p : UnitS3 × Completion.PositiveTime)
                (v : TangentSpace Completion.ambientEndModel p),
              b (ASDGeometry.openEndMap (d := d) e p)
                (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
                  F e p.1 v.1) ∧
            (∀ e (p : UnitS3 × Completion.PositiveTime)
                (hp : ASDGeometry.openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
                (v : TangentSpace Completion.ambientEndModel p),
              let q := ASDGeometry.endBoundaryPoint (G₀ d) e p hp
              let w := ASDGeometry.endSpatialVector (G₀ d) e p hp v
              let a := b (ASDGeometry.openEndMap (d := d) e p)
                (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v)
              a = bEnd e q w ∧
              a - x.val * η e q w = ((bd e).val q w 0 0).im ∧
              (bd e).val q w = (a - x.val * η e q w) • BoundaryModel.generator ∧
              ((q ∈ puncturedTube (ASDGeometry.endKnot (K := K) e) →
                  ρ ≤ ‖(tubeInverse (ASDGeometry.endKnot (K := K) e) q).2‖) →
                η e q = 0 ∧ a = ((bd e).val q w 0 0).im ∧
                (bd e).val q w = a • BoundaryModel.generator)) ∧
            (∀ e (p : Source) (t : Completion.EndTime),
              let z := (p, seamClock d t)
              ∀ v : TangentSpace IT z,
                b (actualSeamTubeMap d e z) (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                  F e (tubeMap (ASDGeometry.endKnot (K := K) e) p)
                    (mfderiv sourceModel I₃ (tubeMap (ASDGeometry.endKnot (K := K) e)) p v.1)) ∧
            ∀ e (p : Source) (t : Completion.EndTime), ‖p.2‖ < ρ / 2 →
              let z := (p, seamClock d t)
              ∀ v : TangentSpace IT z,
                b (actualSeamTubeMap d e z) (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                  β e p.1 v.1.1 := the_same_baseline_matches_both_entire_ends_for_each_prescribed_cutoff.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPrescribedCutoffMatchesBothEntireEnds
