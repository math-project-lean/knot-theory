import Pro002V004.OriginalEndCompactCoreLinearLift
import Pro002V004.OriginalFixedEndStripTimeSet
import Pro002Resume.OriginalEndJointRankOneCoefficients

noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndRegionSmoothFrame
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002V004.OriginalGivenEndRegionInverse
open Pro002V004.OriginalEndCompactCoreLinearLift
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open Pro002V004.OriginalFixedEndStripTimeSet
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalActualFixedStripCoreLift
universe u

/-- The retained actual end chart and the original measured source frame
supply one fixed nonzero strip lift of every unchanged compact boundary
core vector. The cutoff is selected before that vector. The output is an
original InputCore in the caller's same SourceSet, and its literal physical
coefficient and compact support are retained. -/
theorem actual_frames_and_the_given_end_chart_supply_one_fixed_strip_core_lift
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hNu : 0 < (nu : ℝ))
    (side : Bool) (anchor : Circle) (sigma : ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let B := KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)
    let Core := FixedCone.compactSmoothCore
      (ASDGeometry.endKnot (K := K) side) (nu : ℝ) anchor
    let XT := ASDLinearization.SourceSpace S.measure 1
    let NativeCore := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint 1
    ∀ (U : TopologicalSpace.Opens P)
      (cyl : (B × ↥(Set.Ioi (1 : ℝ))) ≃ₜ U),
      (∀ p, ((cyl p).val).val =
        ASDGeometry.openEndMap (K := K) (d := disk) side
          (p.1.val,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩)) →
    ∀ (SX : Submodule ℝ XT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1),
    ∃ (eta : ℝ → ℝ) (J : Set ↥Completion.PositiveTime),
      ContDiff ℝ ∞ eta ∧ HasCompactSupport eta ∧
      tsupport eta ⊆ Ioo (1 : ℝ) 2 ∧ eta (3/2) = 1 ∧
      (∀ t, 0 ≤ eta t ∧ eta t ≤ 1) ∧ IsCompact J ∧
      (∀ t : ↥Completion.PositiveTime, t ∉ J → eta t.val = 0) ∧
      (∀ t ∈ J, 1 < t.val ∧ t.val < 2) ∧
      (∃ h0 : MemLp eta 2 (volume : Measure ℝ),
        MemLp (deriv eta) 2 (volume : Measure ℝ) ∧ 0 < ‖h0.toLp eta‖) ∧
      ∃ (lift : Core →ₗ[ℝ] SX) (core : Core → NativeCore),
        (∀ u, lift u = actualOriginalCoreInSourceSubmodule S 1 SX hSX (core u)) ∧
        (∀ (u : Core) (p : B × ↥Completion.PositiveTime), 1 < p.2.val →
          actualEndRankOneCoefficients S.bundle side (nu : ℝ) anchor (core u).val.val p =
            eta p.2.val • temporalSignedRead sigma
              (FixedCone.fieldCoordinates (ASDGeometry.endKnot (K := K) side)
                (nu : ℝ) anchor (FixedCone.smoothNativeField _ u.val) p.1)) ∧
        (∀ (u : Core) (q : P),
          q ∉ actualEndMap S.completion side ''
            (tsupport (FixedCone.fieldCoordinates (ASDGeometry.endKnot (K := K) side)
              (nu : ℝ) anchor (FixedCone.smoothNativeField _ u.val)) ×ˢ J) →
          (core u).val.val q = 0) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro B Core XT NativeCore U cyl hCylinder SX hSX
  obtain ⟨eta,J,hEta,hCompact,hSupport,hCenter,hUnit,hJ,hEtaZero,hTime,hLp⟩ :=
    the_fixed_reference_strip_cutoff_has_one_actual_compact_time_set
  let r := sameGivenEndRegionInverse S.completion side U cyl
  obtain ⟨hr,hInv,hFar,hOnCyl,hImage⟩ :=
    same_given_end_chart_has_its_actual_positive_cylinder_inverse
      S.completion side U cyl hCylinder
  have hJU (b : B) (t : ↥Completion.PositiveTime) (ht : t ∈ J) :
      actualEndMap S.completion side (b,t) ∈ U := by
    apply hImage (Set.univ ×ˢ J) (fun p hp => (hTime p.2 hp.2).1)
    exact ⟨(b,t),⟨Set.mem_univ b,ht⟩,rfl⟩
  obtain ⟨lift,core,hLift,hRead,_hOutside,hCoreSupport⟩ :=
    actual_source_frames_lift_the_same_compact_boundary_core_linearly
      S hFrame hGeom hNu side anchor U r hr hInv hFar 1 sigma eta hEta
        J hJ hEtaZero hJU SX hSX
  refine ⟨eta,J,hEta,hCompact,hSupport,hCenter,hUnit,hJ,hEtaZero,hTime,hLp,
    lift,core,hLift,?_,hCoreSupport⟩
  intro u p hp
  let p' : B × ↥(Set.Ioi (1 : ℝ)) := (p.1,⟨p.2.val,hp⟩)
  let q : U := cyl p'
  have hForward : q.val = actualEndMap S.completion side p := by
    apply Subtype.ext
    exact hCylinder p'
  have hR : r q = p := hOnCyl p'
  apply PiLp.ext
  intro i
  have h := hRead u q i
  simp only [actualEndRegionDirection_value,hR] at h
  rw [hForward] at h
  rw [hR] at h
  exact h

/-- The literal original zero-jet read of a compact strip core is supported
in the same retained inner strip. This supplies the support premise for
the original body-only square-partition reconstruction. -/
theorem the_same_native_core_zero_read_keeps_its_given_inner_strip_support
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (side : Bool) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let B := KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)
    let NativeCore := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 1
    ∀ (b : NativeCore) (L : Set B) (J : Set ↥Completion.PositiveTime),
      (∀ t ∈ J, 1 < t.val ∧ t.val < 2) →
      (∀ q : P, q ∉ actualEndMap S.completion side '' (L ×ˢ J) → b.val.val q = 0) →
    ∀ (endRegion : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (K := K) (d := disk) e z ∉
            Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (K := K) (d := disk) e z ∉
          Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    ∀ (sourceIndex : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
      (value : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure),
      ((fun q => value q) =ᵐ[S.measure] fun q =>
        (WithLp.toLp 2 (fun j : Fin 12 => ((jet b) 0 q) (sourceIndex.symm j)) :
          EuclideanSpace ℝ (Fin 12))) →
      ∀ᵐ q ∂S.measure, value q ≠ 0 → q ∈ endRegion side ∧ readTime side q < 2 := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro B NativeCore jet b L J hTime hZero endRegion readTime hRegion hTimeRead
    sourceIndex value hValue
  have hImage : actualEndMap S.completion side '' (L ×ˢ J) ⊆
      {q : P | q ∈ endRegion side ∧ readTime side q < 2} := by
    rintro q ⟨p,hp,rfl⟩
    let hz := actual_boundary_cylinder_is_off_surface S.completion side p
    have ht := hTime p.2 hp.2
    refine ⟨(hRegion side _).mpr ⟨(p.1.val,p.2),hz,ht.1,rfl⟩,?_⟩
    change readTime side (ASDGeometry.endPoint S.completion side (p.1.val,p.2) hz) < 2
    rw [hTimeRead side (p.1.val,p.2) hz ht.1]
    exact ht.2
  filter_upwards [hValue,(b.val.property.2 (0 : Fin 2)).coeFn_toLp] with q hV hJ0
  intro hNonzero
  by_contra hOutside
  have hq : q ∉ actualEndMap S.completion side '' (L ×ˢ J) :=
    fun h => hOutside (hImage h)
  have hb : b.val.val q = 0 := hZero q hq
  have hJetZero : (jet b) 0 q = 0 := by
    change (jet b) 0 q =
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val 0 q at hJ0
    rw [hJ0,actual_original_native_zero_jet_readout S 1 b.val.val q,hb,map_zero]
  apply hNonzero
  rw [hV,hJetZero]
  rfl

end Pro002V004.OriginalActualFixedStripCoreLift
