import KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverSuppliersBundle
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

set_option synthInstance.maxHeartbeats 1000000

/-! Exact-body qualification composition.
Only import headers and anonymous section boundaries are new.
Original comments retain their historical status; current verification
and adoption status is recorded separately in actual receipts. -/

/- BEGIN EXACT BODY 1: KnotHolonomy.ContractRevision20261027.NativeActualAmbientEndLongitude -/
section

/-!
The actual ambient end matrix, in the original boundary sphere/tube and seam
coordinates, has the actual longitude germ at every original end-axis point.
The same cutoff, physical normal radius and every original EndTime, including
zero, are retained. The temporal and spatial weights are not changed.
This supplies a concrete germ of the actual Abar/end summand. Its conversion
to the B-dependent chart base and the full-axis cover coefficient remain
separate obligations; no smooth pullback of an arbitrary form is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
  (regularLongitudeMatrix regularLongitudeMatrix_apply)
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Family KnotHolonomy.Family.SU2Characters
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261025
open NativeOriginalEndMetricCutoff NativeOriginalSeamMetric
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryRelativeReduction NativeActualBoundarySmoothEndMatrix
open NativeActualBoundaryNormalFormConverse
open NativeActualBoundaryEndSphereMatrix NativeActualBoundaryAmbientEndMatrix
open NativeActualBoundaryEndCoefficient NativeActualEndCorrectionCutoff
open NormalCone CompatibleCover SU2HilbertTrace

attribute [local instance] LieRing.ofAssociativeRing


namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientEndLongitude

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Completion.Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

/-- The genuine actual source coefficient equals its original nonzero
longitude form throughout the original physical inner normal disk. -/
theorem actualRegularizedSourceMatrix_eq_longitude_near_axis
    (omega : ℝ) (side : Bool) (x : Source)
    (hx : ‖x.2‖ ≤ actualBoundaryUniformNormalRadius G E nu ell B hB / 4) :
    actualRegularizedSourceMatrix G E nu ell B hB omega side x =
      regularLongitudeMatrix (actualBoundaryLongitudeCovector nu ell B hB side) x := by
  apply ContinuousLinearMap.ext
  intro v
  rw [actualRegularizedSourceMatrix_apply, regularLongitudeMatrix_apply,
    (actualBoundaryAngularCutoff_properties G E nu ell B hB).2.1 _ (norm_nonneg _) hx,
    sub_self, mul_zero, zero_mul, zero_smul, add_zero]

/-- Equality of the actual sphere one-forms, with the same inverse tube
derivative. The genuine collar membership is retained. -/
theorem actualBoundarySphereMatrix_eq_longitude_near_axis
    (omega : ℝ) (side : Bool) (q : S3)
    (hq : q ∈ actualBoundarySphereCollar nu ell B hB side)
    (hr : ‖((tubularHomeomorph (endKnot (K := K) side)).symm q).2‖ ≤
      actualBoundaryUniformNormalRadius G E nu ell B hB / 4) :
    actualBoundarySphereMatrix G E nu ell B hB omega side q =
      manifoldPullback (𝓡 3) sourceModel
        (regularLongitudeMatrix (actualBoundaryLongitudeCovector nu ell B hB side))
        (tubularHomeomorph (endKnot (K := K) side)).symm q := by
  rw [actualBoundarySphereMatrix_eq_tube G E nu ell B hB omega side q hq]
  apply ContinuousLinearMap.ext
  intro v
  change actualRegularizedSourceMatrix G E nu ell B hB omega side
      ((tubularHomeomorph (endKnot (K := K) side)).symm q)
      (mfderiv (𝓡 3) sourceModel (tubularHomeomorph (endKnot (K := K) side)).symm q v) = _
  exact congrArg (fun A => A
    (mfderiv (𝓡 3) sourceModel (tubularHomeomorph (endKnot (K := K) side)).symm q v))
    (actualRegularizedSourceMatrix_eq_longitude_near_axis G E nu ell B hB omega side _ hr)

/-- The actual longitude pullback, using both original inverse maps and their
actual derivatives. No connection or coordinate coefficient is chosen anew. -/
def actualAmbientEndLongitudeMatrix (side : Bool) :
    letI := G.ambientCharts
    TangentMatrixForm (𝓡 4) (M := Ambient d) := by
  letI := G.ambientCharts
  exact manifoldPullback (𝓡 4) (𝓡 3)
    (manifoldPullback (𝓡 3) sourceModel
      (regularLongitudeMatrix (actualBoundaryLongitudeCovector nu ell B hB side))
      (tubularHomeomorph (endKnot (K := K) side)).symm)
    (actualSeamBoundaryPoint G side)

theorem actualAmbientEndLongitudeMatrix_apply (side : Bool) (q : Ambient d) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) q,
      actualAmbientEndLongitudeMatrix G nu ell B hB side q v =
        actualBoundaryLongitudeCovector nu ell B hB side
          ((tubularHomeomorph (endKnot (K := K) side)).symm
            (actualSeamBoundaryPoint G side q)).1
          (mfderiv (𝓡 3) sourceModel
            (tubularHomeomorph (endKnot (K := K) side)).symm
            (actualSeamBoundaryPoint G side q)
            (mfderiv (𝓡 4) (𝓡 3) (actualSeamBoundaryPoint G side) q v)).1 • H := by
  letI := G.ambientCharts
  intro v
  exact regularLongitudeMatrix_apply _ _ _

theorem actualAmbientEndLongitudeMatrix_su2 (side : Bool) (q : Ambient d) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) q,
      actualAmbientEndLongitudeMatrix G nu ell B hB side q v ∈ su2 := by
  letI := G.ambientCharts
  intro v
  rw [actualAmbientEndLongitudeMatrix_apply]
  exact su2.smul_mem _ H_mem_su2

/-- The same full SU2 killing gauge preserves the actual longitude matrix,
with the original generator H and every ambient tangent. -/
theorem actualAmbientEndLongitudeMatrix_conjugates (side : Bool) (q : Ambient d)
    (w : N2) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) q,
      (killingGauge ell w : Matrix2) *
          actualAmbientEndLongitudeMatrix G nu ell B hB side q v *
          (((killingGauge ell w)⁻¹ : SU2) : Matrix2) =
        actualAmbientEndLongitudeMatrix G nu ell B hB side q v := by
  letI := G.ambientCharts
  intro v
  rw [actualAmbientEndLongitudeMatrix_apply, Matrix.mul_smul, Matrix.smul_mul,
    killingGauge_conjugates_H]

/-- Equality of the actual original ambient forms throughout the genuine
small inverse-tube region. There is no assumed pullback or flatness identity. -/
theorem actualAmbientEndMatrix_eq_longitude_near_axis
    (omega : ℝ) (side : Bool) (q : Ambient d)
    (hq : actualSeamBoundaryPoint G side q ∈ actualBoundarySphereCollar nu ell B hB side)
    (hr : ‖((tubularHomeomorph (endKnot (K := K) side)).symm
        (actualSeamBoundaryPoint G side q)).2‖ ≤
      actualBoundaryUniformNormalRadius G E nu ell B hB / 4) :
    letI := G.ambientCharts
    actualAmbientEndMatrix G E nu ell B hB omega side q =
      actualAmbientEndLongitudeMatrix G nu ell B hB side q := by
  letI := G.ambientCharts
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun A => A (mfderiv (𝓡 4) (𝓡 3)
    (actualSeamBoundaryPoint G side) q v))
    (actualBoundarySphereMatrix_eq_longitude_near_axis G E nu ell B hB omega side _ hq hr)

private theorem inverseTube_knot (L : Representative) (c : Circle) :
    (tubularHomeomorph L).symm (L c) = (c, (0 : N2)) := by
  have hs : (c, (0 : N2)) ∈ (tubularHomeomorph L).source := by
    change ‖(0 : N2)‖ < tubeRadius L
    simpa only [norm_zero] using tubeRadius_pos L
  have h := (tubularHomeomorph L).left_inv hs
  rw [tubularHomeomorph_apply, tubeMap_zero] at h
  exact h

/-- An actual open-neighborhood equality at every original closed-end axis
point, including time zero. The normal smallness is proved from continuity
and the actual positive R_B, not inserted as a final-output hypothesis. -/
theorem actualAmbientEndMatrix_longitude_originalEnd_axis_germ
    (omega : ℝ) (side : Bool) (c : Circle) (t : EndTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ᶠ q in 𝓝 (originalEndWithZero d side ((endKnot (K := K) side) c, t)),
      actualAmbientEndMatrix G E nu ell B hB omega side q =
        actualAmbientEndLongitudeMatrix G nu ell B hB side q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let L := endKnot (K := K) side
  let q0 := originalEndWithZero d side (L c, t)
  have hq0 : q0 ∈ originalSeamOpen G side := by
    apply originalClosedEnd_subset_seam G side
    rw [originalClosedEnd_eq_range]
    exact ⟨(L c, t), rfl⟩
  have hpoint : actualSeamBoundaryPoint G side q0 = L c :=
    actualSeamBoundaryPoint_end G side (L c, t)
  have hcollar : actualSeamBoundaryPoint G side q0 ∈
      actualBoundarySphereCollar nu ell B hB side := by
    rw [hpoint]
    exact actualBoundarySphereCollar_contains_knot nu ell B hB side ⟨c, rfl⟩
  have htarget : actualSeamBoundaryPoint G side q0 ∈ (tubularHomeomorph L).target :=
    actualBoundarySphereCollar_subset_tube nu ell B hB side hcollar
  have hp : ContinuousAt (actualSeamBoundaryPoint G side) q0 :=
    ((actualSeamBoundaryPoint_smooth G side q0 hq0).contMDiffAt
      ((originalSeamOpen G side).isOpen.mem_nhds hq0)).continuousAt
  have hi : ContinuousAt (tubularHomeomorph L).symm (actualSeamBoundaryPoint G side q0) :=
    ((tubularHomeomorph_contMDiffOn_symm L _ htarget).contMDiffAt
      ((tubularHomeomorph L).open_target.mem_nhds htarget)).continuousAt
  let F : Ambient d → Source := fun q =>
    (tubularHomeomorph L).symm (actualSeamBoundaryPoint G side q)
  have hF : ContinuousAt F q0 := hi.comp hp
  have hF0 : F q0 = (c, (0 : N2)) := by
    dsimp only [F]
    rw [hpoint, inverseTube_knot]
  have hsmall0 : F q0 ∈ {x : Source |
      ‖x.2‖ < actualBoundaryUniformNormalRadius G E nu ell B hB / 4} := by
    rw [hF0]
    simpa only [Set.mem_setOf_eq, norm_zero] using
      div_pos (actualBoundaryUniformNormalRadius_properties G E nu ell B hB).1
        (by norm_num : (0 : ℝ) < 4)
  have hsmall := hF.preimage_mem_nhds
    ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds hsmall0)
  have hcol := hp.preimage_mem_nhds
    ((actualBoundarySphereCollar_isOpen nu ell B hB side).mem_nhds hcollar)
  filter_upwards [hsmall, hcol] with q hq hq'
  exact actualAmbientEndMatrix_eq_longitude_near_axis G E nu ell B hB omega side q hq' hq.le

/-- The literal two weights of the SAME reference connection preserve this
actual longitude germ, for both ends and every original closed-end time. -/
theorem actualWeightedAmbientEndMatrix_longitude_originalEnd_axis_germ
    (omega : ℝ) (side : Bool) (c : Circle) (t : EndTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ᶠ q in 𝓝 (originalEndWithZero d side ((endKnot (K := K) side) c, t)),
      actualEndCorrectionCutoff G E side q •
          (actualEndCorrectionTimeCutoff (actualSeamRealTime G side q) •
            actualAmbientEndMatrix G E nu ell B hB omega side q) =
        actualEndCorrectionCutoff G E side q •
          (actualEndCorrectionTimeCutoff (actualSeamRealTime G side q) •
            actualAmbientEndLongitudeMatrix G nu ell B hB side q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  filter_upwards [actualAmbientEndMatrix_longitude_originalEnd_axis_germ G E nu ell B hB
    omega side c t] with q hq
  rw [hq]

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientEndLongitude
end
end

/- BEGIN EXACT BODY 2: KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverEndBaseGerm -/
section

/-!
Actual circle/time basicness near every active original end-axis point of
every B-dependent normal chart. The base parameter is the inverse of the
already constructed original surface seam after the SAME fixed surface chart.
The original orthogonal normal matrix is inverted only after its actual
orthogonality theorem supplies invertibility. The full original tube radius,
both ends, all B-components and the original time cutoff are retained.

No smoothness of an arbitrary pullback by the branched uniformizer is assumed.
The last theorem derives seam membership and positive time from the actual
nonzero product of the two original cutoff factors. These are actual map
identities and genuine open-neighborhood germs, not a new CoverConnection or
weighted analytic assumption. This source has not been executed.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold Bundle InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions ASDSectors
open KnotHolonomy.ContractRevision20261025
open NativeOriginalEndMetricCutoff NativeOriginalSeamMetric
open NativeActualNormalQuotientCoordinates NativeActualNormalQuotientBundle
open NativeActualNormalizedNormalCharts NativeActualNormalBundleCore
open NativeActualSurfaceOrientationCoefficient
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeAdaptedNormalCharts NativeActualRelativeAdaptedNormalFrame
open NativeActualRelativeNormalConnectionPullback NativeActualRelativeNormalMetric
open NativeActualRelativeGaugedNormalCharts NativeActualRelativeGaugedNormalFrame
open NativeActualRelativeGaugedNormalTransition NativeActualRelativeNormalEndAgreement
open NativeActualRelativeEndFlatLocalConnection NativeActualRelativeEndFlatConnection
open NativeActualPreferredBaseRestrictedNormalCharts NativeActualPreferredOriginalEndConnectionRate
open NativeActualFinalConeMetricData NativeActualBoundaryNormalCharts
open NativeActualPreferredConeOverlap NativeActualNormalEndParameterRegularity
open NativeActualSurfaceProductEndMetric NativeActualBoundaryAmbientEndMatrix
open NativeActualEndCorrectionCutoff
open KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverEndCoordinates


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverEndBaseGerm

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d)
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

/-- The actual original circle and seam time, depending only on the original
two base coordinates. No new inverse or time parametrization is chosen. -/
def actualBoundaryChartEndBaseParameter (side : Bool) (s : Surface d)
    (y : Model 2) : Circle × SeamTime d :=
  (actualSurfaceSeamHomeomorph G side).symm ((fixedSurfaceChart G s).symm y)

theorem actualBoundaryChartEndBaseParameter_originalEnd (side : Bool)
    (s : Surface d) (c : Circle) (t : EndTime)
    (hb : originalEndSurfacePoint d side c t ∈ (fixedSurfaceChart G s).source) :
    actualBoundaryChartEndBaseParameter G side s
      (fixedSurfaceChart G s (originalEndSurfacePoint d side c t)) =
        (c, seamTimeOfEndTime d t) := by
  change (actualSurfaceSeamHomeomorph G side).symm
    ((fixedSurfaceChart G s).symm
      (fixedSurfaceChart G s (originalEndSurfacePoint d side c t))) = _
  rw [(fixedSurfaceChart G s).left_inv hb]
  have he : (actualSurfaceSeamHomeomorph G side) (c, seamTimeOfEndTime d t) =
      originalEndSurfacePoint d side c t :=
    originalSurfaceSeam_nonnegative_time G side c t
  rw [← he]
  exact (actualSurfaceSeamHomeomorph G side).left_inv (mem_univ _)

/-- Actual joint smoothness comes from the original surface seam inverse
and fixed surface chart inverse, on their genuine original domains. -/
theorem actualBoundaryChartEndBaseParameter_contMDiffAt (side : Bool)
    (s : Surface d) (y : Model 2)
    (hy : y ∈ (fixedSurfaceChart G s).target)
    (hs : (fixedSurfaceChart G s).symm y ∈
      (actualSurfaceSeamHomeomorph G side).target) :
    ContMDiffAt 𝓘(ℝ, Model 2) surfaceEndModel ∞
      (actualBoundaryChartEndBaseParameter G side s) y := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hi := (actualSurfaceSeamHomeomorph_symm_contMDiffOn G side).contMDiffAt
    ((actualSurfaceSeamHomeomorph G side).open_target.mem_nhds hs)
  exact hi.comp y (fixedSurfaceInverse_smoothAt G s y hy)

variable (E : FramedSU2Bundle.{u} d G) (nu ell : ℕ)
variable (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

private theorem endSurfaceParts (side : Bool) (s : Surface d) (c : Circle) (t : EndTime)
    (hp : surfaceMap d (originalEndSurfacePoint d side c t) ∈
      (actualBoundaryNormalChart G E nu ell B hB s).chart.target) :
    originalEndSurfacePoint d side c t ∈ normalizedBaseSet G s ∧
      originalEndSurfacePoint d side c t ∈ (fixedSurfaceChart G s).source := by
  have hp' := actualFinalNormalChart_target_subset_preferred G s
    ((actualBoundaryNormalChart_target G E nu ell B hB s _).mp hp).1
  have hu := actualPreferredRestrictedNormalChart_target_subset G s hp'
  exact (actualRelativeGaugedChart_surface_target_iff G s
    (originalEndSurfacePoint d side c t)).mp hu

private theorem endNormalInverse (side : Bool) (s : Surface d) (c : Circle) (t : EndTime)
    (hp : surfaceMap d (originalEndSurfacePoint d side c t) ∈
      (actualBoundaryNormalChart G E nu ell B hB s).chart.target) :
    let R := actualRelativeSeamChartMatrix G side s
      (fixedSurfaceChart G s (originalEndSurfacePoint d side c t))
    R.IsInvertible ∧ ∀ n : N2, ‖R.inverse n‖ = ‖n‖ := by
  let R := actualRelativeSeamChartMatrix G side s
    (fixedSurfaceChart G s (originalEndSurfacePoint d side c t))
  have hp' := endSurfaceParts G E nu ell B hB side s c t hp
  have hy := actualRelativeSeamConnectionDomain_originalEnd G side s c t hp'.1 hp'.2
  have horth : ∀ a b : Model 2, inner ℝ (R a) (R b) = inner ℝ a b :=
    actualRelativeSeamChartMatrix_orthogonal G side s _ hy
  let L : Model 2 →ₗᵢ[ℝ] Model 2 := R.toLinearMap.isometryOfInner horth
  have hsurj : Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) rfl).mp L.injective
  have hR : R.IsInvertible := by
    refine ⟨(LinearIsometryEquiv.ofSurjective L hsurj).toContinuousLinearEquiv, ?_⟩
    apply ContinuousLinearMap.ext
    intro a
    rfl
  refine ⟨hR, ?_⟩
  intro n
  have hn : ∀ a, ‖R a‖ = ‖a‖ :=
    (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) R).mpr horth
  calc
    ‖R.inverse n‖ = ‖R (R.inverse n)‖ := (hn _).symm
    _ = ‖n‖ := congrArg norm (hR.self_apply_inverse n)

/-- Solve the actual orthogonal normal frame at the original full tube
radius. This is the same B-chart map, with no enlarged chart membership. -/
theorem actualBoundaryChart_originalEnd_normal_reconstruction
    (side : Bool) (s : Surface d) (c : Circle) (t : EndTime)
    (hp : surfaceMap d (originalEndSurfacePoint d side c t) ∈
      (actualBoundaryNormalChart G E nu ell B hB s).chart.target)
    (n : N2) (hn : ‖n‖ < tubeRadius (endKnot (K := K) side)) :
    (actualBoundaryNormalChart G E nu ell B hB s).chart
      (originalFourCoordinateSplit.symm
        (fixedSurfaceChart G s (originalEndSurfacePoint d side c t), n)) =
      originalEndWithZero d side
        (tubeMap (endKnot (K := K) side)
          (c, (actualRelativeSeamChartMatrix G side s
            (fixedSurfaceChart G s (originalEndSurfacePoint d side c t))).inverse n), t) := by
  let R := actualRelativeSeamChartMatrix G side s
    (fixedSurfaceChart G s (originalEndSurfacePoint d side c t))
  have hR := endNormalInverse G E nu ell B hB side s c t hp
  have hv : ‖R.inverse n‖ < tubeRadius (endKnot (K := K) side) := by
    rw [hR.2 n]
    exact hn
  have he := actualBoundaryChart_originalEnd_apply_coordinates
    G E nu ell B hB side s c t hp (R.inverse n) hv
  rw [hR.1.self_apply_inverse n] at he
  exact he

/-- The actual ambient seam inverse has the same original circle and time
for every normal vector in the original tube. -/
theorem actualBoundaryChart_originalEnd_circle_time
    (side : Bool) (s : Surface d) (c : Circle) (t : EndTime)
    (hp : surfaceMap d (originalEndSurfacePoint d side c t) ∈
      (actualBoundaryNormalChart G E nu ell B hB s).chart.target)
    (n : N2) (hn : ‖n‖ < tubeRadius (endKnot (K := K) side)) :
    (((tubularHomeomorph (endKnot (K := K) side)).symm
        (actualSeamBoundaryPoint G side
          ((actualBoundaryNormalChart G E nu ell B hB s).chart
            (originalFourCoordinateSplit.symm
              (fixedSurfaceChart G s (originalEndSurfacePoint d side c t), n))))).1,
      actualSeamRealTime G side
        ((actualBoundaryNormalChart G E nu ell B hB s).chart
          (originalFourCoordinateSplit.symm
            (fixedSurfaceChart G s (originalEndSurfacePoint d side c t), n)))) =
        (c, (t : ℝ)) := by
  let R := actualRelativeSeamChartMatrix G side s
    (fixedSurfaceChart G s (originalEndSurfacePoint d side c t))
  have hR := endNormalInverse G E nu ell B hB side s c t hp
  have hv : (c, R.inverse n) ∈ (tubularHomeomorph (endKnot (K := K) side)).source := by
    change ‖R.inverse n‖ < tubeRadius (endKnot (K := K) side)
    rw [hR.2 n]
    exact hn
  have hi := (tubularHomeomorph (endKnot (K := K) side)).left_inv hv
  rw [tubularHomeomorph_apply] at hi
  rw [actualBoundaryChart_originalEnd_normal_reconstruction
    G E nu ell B hB side s c t hp n hn,
    actualSeamBoundaryPoint_end, actualSeamRealTime_end, hi]

private def endBaseDomain (side : Bool) (s : Surface d) : Set (Model 2) :=
  fixedSurfaceDomain G (actualBoundaryNormalChart G E nu ell B hB s) s ∩
    (fixedSurfaceChart G s).symm ⁻¹' (actualSurfaceSeamHomeomorph G side).target

private theorem endBaseDomain_isOpen (side : Bool) (s : Surface d) :
    IsOpen (endBaseDomain G E nu ell B hB side s) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hi : ContinuousOn (fixedSurfaceChart G s).symm
      (fixedSurfaceDomain G (actualBoundaryNormalChart G E nu ell B hB s) s) :=
    (continuousOn_extChartAt_symm (I := 𝓡 2) s).mono (fun y hy => hy.1)
  exact hi.isOpen_inter_preimage
    (fixedSurfaceDomain_isOpen G (actualBoundaryNormalChart G E nu ell B hB s) s)
    (actualSurfaceSeamHomeomorph G side).open_target

private theorem circleTimeAtBase (side : Bool) (s : Surface d) (y : Model 2)
    (hy : y ∈ endBaseDomain G E nu ell B hB side s)
    (ht : 0 < ((actualBoundaryChartEndBaseParameter G side s y).2 : ℝ))
    (n : N2) (hn : ‖n‖ < tubeRadius (endKnot (K := K) side)) :
    (((tubularHomeomorph (endKnot (K := K) side)).symm
        (actualSeamBoundaryPoint G side
          ((actualBoundaryNormalChart G E nu ell B hB s).chart
            (originalFourCoordinateSplit.symm (y, n))))).1,
      actualSeamRealTime G side
        ((actualBoundaryNormalChart G E nu ell B hB s).chart
          (originalFourCoordinateSplit.symm (y, n)))) =
      ((actualBoundaryChartEndBaseParameter G side s y).1,
        ((actualBoundaryChartEndBaseParameter G side s y).2 : ℝ)) := by
  let a := actualBoundaryChartEndBaseParameter G side s y
  let t : EndTime := ⟨(a.2 : ℝ), le_of_lt ht⟩
  have htime : seamTimeOfEndTime d t = a.2 := Subtype.ext rfl
  have hp : originalEndSurfacePoint d side a.1 t = (fixedSurfaceChart G s).symm y := by
    rw [← originalSurfaceSeam_nonnegative_time G side a.1 t, htime]
    exact (actualSurfaceSeamHomeomorph G side).right_inv hy.2
  have hb : surfaceMap d (originalEndSurfacePoint d side a.1 t) ∈
      (actualBoundaryNormalChart G E nu ell B hB s).chart.target := by
    rw [hp]
    exact hy.1.2
  have hbase : fixedSurfaceChart G s (originalEndSurfacePoint d side a.1 t) = y := by
    rw [hp]
    exact (fixedSurfaceChart G s).right_inv hy.1.1
  have he := actualBoundaryChart_originalEnd_circle_time
    G E nu ell B hB side s a.1 t hb n hn
  rw [hbase] at he
  exact he

private theorem baseCoordinates_continuous : Continuous (baseCoordinates : Model 4 → Model 2) := by
  have he : (baseCoordinates : Model 4 → Model 2) =
      (fun z => (originalFourCoordinateSplit z).1) :=
    funext actualBaseCoordinates_eq_originalSplit
  rw [he]
  exact originalFourCoordinateSplit.continuous.fst

private theorem circleTimeGerm (side : Bool) (s : Surface d) (z₀ : Model 4)
    (hy : baseCoordinates z₀ ∈ endBaseDomain G E nu ell B hB side s)
    (ht : 0 < ((actualBoundaryChartEndBaseParameter G side s (baseCoordinates z₀)).2 : ℝ))
    (hn : normalProjection z₀ = 0) :
    (fun z : Model 4 =>
      (((tubularHomeomorph (endKnot (K := K) side)).symm
          (actualSeamBoundaryPoint G side
            ((actualBoundaryNormalChart G E nu ell B hB s).chart z))).1,
        actualSeamRealTime G side
          ((actualBoundaryNormalChart G E nu ell B hB s).chart z))) =ᶠ[𝓝 z₀]
      (fun z : Model 4 =>
        ((actualBoundaryChartEndBaseParameter G side s (baseCoordinates z)).1,
          ((actualBoundaryChartEndBaseParameter G side s (baseCoordinates z)).2 : ℝ))) := by
  have hsm := actualBoundaryChartEndBaseParameter_contMDiffAt G side s
    (baseCoordinates z₀) hy.1.1 hy.2
  have htc : ContinuousAt
      (fun y => ((actualBoundaryChartEndBaseParameter G side s y).2 : ℝ))
      (baseCoordinates z₀) :=
    continuous_subtype_val.continuousAt.comp hsm.continuousAt.snd
  have hpos : ∀ᶠ y in 𝓝 (baseCoordinates z₀),
      0 < ((actualBoundaryChartEndBaseParameter G side s y).2 : ℝ) :=
    htc.preimage_mem_nhds (isOpen_Ioi.mem_nhds ht)
  have hbase : ∀ᶠ z in 𝓝 z₀,
      baseCoordinates z ∈ endBaseDomain G E nu ell B hB side s :=
    baseCoordinates_continuous.continuousAt.preimage_mem_nhds
      ((endBaseDomain_isOpen G E nu ell B hB side s).mem_nhds hy)
  have hpos' : ∀ᶠ z in 𝓝 z₀,
      0 < ((actualBoundaryChartEndBaseParameter G side s (baseCoordinates z)).2 : ℝ) :=
    baseCoordinates_continuous.continuousAt.preimage_mem_nhds hpos
  have hnormal : ∀ᶠ z in 𝓝 z₀,
      ‖normalProjection z‖ < tubeRadius (endKnot (K := K) side) :=
    (isOpen_lt normalProjection.continuous.norm continuous_const).mem_nhds
      (by
        change ‖normalProjection z₀‖ < tubeRadius (endKnot (K := K) side)
        rw [hn, norm_zero]
        exact tubeRadius_pos _)
  filter_upwards [hbase, hpos', hnormal] with z hz ht' hn'
  have he := circleTimeAtBase G E nu ell B hB side s
    (baseCoordinates z) hz ht' (normalProjection z) hn'
  have hsplit : originalFourCoordinateSplit.symm (baseCoordinates z, normalProjection z) = z := by
    rw [actualBaseCoordinates_eq_originalSplit, actualNormalProjection_eq_originalSplit]
    exact originalFourCoordinateSplit.symm_apply_apply z
  simpa only [hsplit] using he

/-- A genuine joint base/normal neighborhood germ at every original positive-time
end-axis point lying in the same B-chart. In particular it covers the activation
threshold t=1/2 as well as every active point; actual base smoothness is supplied. -/
theorem actualBoundaryChart_originalEnd_base_germ
    (side : Bool) (s : Surface d) (c : Circle) (t : EndTime)
    (hp : surfaceMap d (originalEndSurfacePoint d side c t) ∈
      (actualBoundaryNormalChart G E nu ell B hB s).chart.target)
    (ht : 0 < (t : ℝ)) :
    ContMDiffAt 𝓘(ℝ, Model 2) surfaceEndModel ∞
      (actualBoundaryChartEndBaseParameter G side s)
      (fixedSurfaceChart G s (originalEndSurfacePoint d side c t)) ∧
    (fun z : Model 4 =>
      (((tubularHomeomorph (endKnot (K := K) side)).symm
          (actualSeamBoundaryPoint G side
            ((actualBoundaryNormalChart G E nu ell B hB s).chart z))).1,
        actualSeamRealTime G side
          ((actualBoundaryNormalChart G E nu ell B hB s).chart z))) =ᶠ[
            𝓝 (originalFourCoordinateSplit.symm
              (fixedSurfaceChart G s (originalEndSurfacePoint d side c t), 0))]
      (fun z : Model 4 =>
        ((actualBoundaryChartEndBaseParameter G side s (baseCoordinates z)).1,
          ((actualBoundaryChartEndBaseParameter G side s (baseCoordinates z)).2 : ℝ))) := by
  let y := fixedSurfaceChart G s (originalEndSurfacePoint d side c t)
  have hb := (endSurfaceParts G E nu ell B hB side s c t hp).2
  have hi : (fixedSurfaceChart G s).symm y = originalEndSurfacePoint d side c t :=
    (fixedSurfaceChart G s).left_inv hb
  have hy : y ∈ endBaseDomain G E nu ell B hB side s := by
    refine ⟨⟨(fixedSurfaceChart G s).map_source hb, ?_⟩, ?_⟩
    · change surfaceMap d ((fixedSurfaceChart G s).symm y) ∈
        (actualBoundaryNormalChart G E nu ell B hB s).chart.target
      rw [hi]
      exact hp
    · change (fixedSurfaceChart G s).symm y ∈
        (actualSurfaceSeamHomeomorph G side).target
      rw [hi, actualSurfaceSeamHomeomorph_target]
      exact ⟨(c, seamTimeOfEndTime d t), originalSurfaceSeam_nonnegative_time G side c t⟩
  have hvalue := actualBoundaryChartEndBaseParameter_originalEnd G side s c t hb
  have hpos : 0 < ((actualBoundaryChartEndBaseParameter G side s y).2 : ℝ) := by
    rw [hvalue]
    change 0 < (t : ℝ)
    linarith
  refine ⟨actualBoundaryChartEndBaseParameter_contMDiffAt G side s y hy.1.1 hy.2, ?_⟩
  apply circleTimeGerm G E nu ell B hB side s (originalFourCoordinateSplit.symm (y, 0))
  · simpa only [actualBaseCoordinates_eq_originalSplit,
      originalFourCoordinateSplit.apply_symm_apply] using hy
  · simpa only [actualBaseCoordinates_eq_originalSplit,
      originalFourCoordinateSplit.apply_symm_apply] using hpos
  · rw [actualNormalProjection_eq_originalSplit, originalFourCoordinateSplit.apply_symm_apply]

private theorem activeAxisRepresentation (side : Bool) (s : Surface d)
    (z₀ : Model 4)
    (hz : z₀ ∈ (actualBoundaryNormalChart G E nu ell B hB s).chart.source)
    (hn : normalProjection z₀ = 0)
    (hseam : (actualBoundaryNormalChart G E nu ell B hB s).chart z₀ ∈ originalSeamOpen G side)
    (ht : 0 < actualSeamRealTime G side
      ((actualBoundaryNormalChart G E nu ell B hB s).chart z₀)) :
    ∃ (c : Circle) (t : EndTime), 0 < (t : ℝ) ∧
      surfaceMap d (originalEndSurfacePoint d side c t) ∈
        (actualBoundaryNormalChart G E nu ell B hB s).chart.target ∧
      z₀ = originalFourCoordinateSplit.symm
        (fixedSurfaceChart G s (originalEndSurfacePoint d side c t), 0) := by
  let C := actualBoundaryNormalChart G E nu ell B hB s
  let q := C.chart z₀
  let a := (originalSeamHomeomorph G side).symm q
  have hq : originalSeamMap d side a = q :=
    (originalSeamHomeomorph G side).right_inv
      (by rw [originalSeamHomeomorph_target]; exact hseam)
  have hsurf : q ∈ range (surfaceMap d) := by
    apply (C.surface_iff z₀ hz).mpr
    apply (originalFourCoordinateSplit_normal_zero_iff z₀).mp
    rw [← actualNormalProjection_eq_originalSplit]
    exact hn
  have hk : a.1 ∈ range (endKnot (K := K) side) := by
    have hs : a ∈ originalSeamMap d side ⁻¹' range (surfaceMap d) := by
      change originalSeamMap d side a ∈ range (surfaceMap d)
      rw [hq]
      exact hsurf
    rw [original_seam_surface_preimage G side] at hs
    exact hs
  obtain ⟨c, hc⟩ := hk
  have ht' : 0 < (a.2 : ℝ) := ht
  let t : EndTime := ⟨(a.2 : ℝ), by change 0 ≤ (a.2 : ℝ); linarith⟩
  have htime : seamTimeOfEndTime d t = a.2 := Subtype.ext rfl
  have he : q = originalEndWithZero d side (endKnot (K := K) side c, t) := by
    rw [← originalSeamMap_nonnegative_time d side (endKnot (K := K) side c, t), htime, hc]
    exact hq.symm
  have hp : surfaceMap d (originalEndSurfacePoint d side c t) ∈ C.chart.target := by
    rw [originalEndSurfacePoint_surfaceMap, ← he]
    exact C.chart.map_source hz
  have hi := actualBoundaryChart_originalEnd_inverse_coordinates
    G E nu ell B hB side s c t hp (0 : N2)
      (by simpa only [norm_zero] using tubeRadius_pos (endKnot (K := K) side))
  rw [tubeMap_zero, ← he, C.chart.left_inv hz] at hi
  refine ⟨c, t, ht', hp, ?_⟩
  simpa only [map_zero] using hi

/-- Every actual B-chart axis point at positive original seam time has the
same genuine circle/time base germ. All original charts and axis points are
covered by actual seam inversion and the existing whole-seam surface preimage. -/
theorem actualBoundaryChart_activeEnd_base_germ
    (side : Bool) (s : Surface d) (z₀ : Model 4)
    (hz : z₀ ∈ (actualBoundaryNormalChart G E nu ell B hB s).chart.source)
    (hn : normalProjection z₀ = 0)
    (hseam : (actualBoundaryNormalChart G E nu ell B hB s).chart z₀ ∈ originalSeamOpen G side)
    (ht : 0 < actualSeamRealTime G side
      ((actualBoundaryNormalChart G E nu ell B hB s).chart z₀)) :
    ContMDiffAt 𝓘(ℝ, Model 2) surfaceEndModel ∞
      (actualBoundaryChartEndBaseParameter G side s) (baseCoordinates z₀) ∧
    (fun z : Model 4 =>
      (((tubularHomeomorph (endKnot (K := K) side)).symm
          (actualSeamBoundaryPoint G side
            ((actualBoundaryNormalChart G E nu ell B hB s).chart z))).1,
        actualSeamRealTime G side
          ((actualBoundaryNormalChart G E nu ell B hB s).chart z))) =ᶠ[𝓝 z₀]
      (fun z : Model 4 =>
        ((actualBoundaryChartEndBaseParameter G side s (baseCoordinates z)).1,
          ((actualBoundaryChartEndBaseParameter G side s (baseCoordinates z)).2 : ℝ))) := by
  obtain ⟨c, t, ht', hp, he⟩ :=
    activeAxisRepresentation G E nu ell B hB side s z₀ hz hn hseam ht
  rw [he]
  simpa only [actualBaseCoordinates_eq_originalSplit,
    originalFourCoordinateSplit.apply_symm_apply] using
    actualBoundaryChart_originalEnd_base_germ G E nu ell B hB side s c t hp (by linarith)

/-- Actual nonvanishing of the original spatial/time weight supplies both
seam membership and t>1/2. No seam, basicness or smoothness premise is added. -/
theorem actualBoundaryChart_cutoffActiveEnd_base_germ
    (side : Bool) (s : Surface d) (z₀ : Model 4)
    (hz : z₀ ∈ (actualBoundaryNormalChart G E nu ell B hB s).chart.source)
    (hn : normalProjection z₀ = 0)
    (hactive : actualEndCorrectionCutoff G E side
        ((actualBoundaryNormalChart G E nu ell B hB s).chart z₀) *
      actualEndCorrectionTimeCutoff (actualSeamRealTime G side
        ((actualBoundaryNormalChart G E nu ell B hB s).chart z₀)) ≠ 0) :
    ContMDiffAt 𝓘(ℝ, Model 2) surfaceEndModel ∞
      (actualBoundaryChartEndBaseParameter G side s) (baseCoordinates z₀) ∧
    (fun z : Model 4 =>
      (((tubularHomeomorph (endKnot (K := K) side)).symm
          (actualSeamBoundaryPoint G side
            ((actualBoundaryNormalChart G E nu ell B hB s).chart z))).1,
        actualSeamRealTime G side
          ((actualBoundaryNormalChart G E nu ell B hB s).chart z))) =ᶠ[𝓝 z₀]
      (fun z : Model 4 =>
        ((actualBoundaryChartEndBaseParameter G side s (baseCoordinates z)).1,
          ((actualBoundaryChartEndBaseParameter G side s (baseCoordinates z)).2 : ℝ))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let q := (actualBoundaryNormalChart G E nu ell B hB s).chart z₀
  have hchi : actualEndCorrectionCutoff G E side q ≠ 0 := left_ne_zero_of_mul hactive
  have hsupp : q ∈ tsupport (actualEndCorrectionCutoff G E side) :=
    subset_tsupport _ hchi
  have hseam : q ∈ originalSeamOpen G side :=
    ((actualEndCorrectionCutoff_properties G E side).2.2.2 hsupp).1
  have ht : (1 / 2 : ℝ) < actualSeamRealTime G side q := by
    by_contra h
    have hz' := actualEndCorrectionTimeCutoff_zero (actualSeamRealTime G side q)
      (le_of_not_gt h)
    apply hactive
    rw [hz', mul_zero]
  exact actualBoundaryChart_activeEnd_base_germ G E nu ell B hB side s z₀ hz hn hseam (by linarith)

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverEndBaseGerm
end
end

/- BEGIN EXACT BODY 3: KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverEndWeightGerm -/
section

/-!
Actual transfer of the positive-time circle/time germ through the ORIGINAL
radius-preserving uniformizer, using only its continuity and base invariance.
The SAME two reference-connection cutoff factors are retained. At every actual
axis point, their product has either a genuine zero germ or the genuine smooth
base-time germ. The threshold t=1/2 belongs to the positive-time branch.

The uniformizer is never assumed smooth at the axis. The ambient end-matrix
longitude/derivative identification and the full K_end patch are separate
suppliers, not hypotheses or conclusions of this file. This is unexecuted
source; no whole CoverConnection, GeometryConditions or analytic completion is
asserted.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold Bundle InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions ASDSectors
open KnotHolonomy.ContractRevision20261025
open NativeOriginalEndMetricCutoff NativeOriginalSeamMetric
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryNormalCharts NativeActualBoundaryLiftCoordinates
open NativeActualRelativeAdaptedNormalCharts NativeActualPreferredBaseRestrictedNormalCharts
open NativeActualBoundaryAmbientEndMatrix NativeActualEndCorrectionCutoff
open KnotHolonomy.ContractRevision20261027
open NativeActualBoundaryCoverEndBaseGerm NativeActualBoundaryCoverCutoffFormula


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverEndWeightGerm

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

private theorem actualCoverPoint_continuousAt (s : Surface d) (z : Model 4)
    (hz : z ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s)) :
    ContinuousAt (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s)) z := by
  have hc := (actualBoundaryNormalChart G E nu ell B hB s).chart.continuousOn.continuousAt
    ((actualBoundaryNormalChart G E nu ell B hB s).chart.open_source.mem_nhds hz)
  exact hc.comp (normalUniformizingCoordinates_continuous nu).continuousAt

private theorem actualBaseCoordinates_smooth : ContDiff ℝ ∞ (baseCoordinates : Model 4 → Model 2) := by
  have he : (baseCoordinates : Model 4 → Model 2) =
      (fun z => (originalFourCoordinateSplit z).1) :=
    funext actualBaseCoordinates_eq_originalSplit
  rw [he]
  exact originalFourCoordinateSplit.contDiff.fst

/-- Literal circle and time of the same actual ambient cover point. -/
def actualBoundaryCoverEndCircleTime (side : Bool) (s : Surface d) (z : Model 4) :
    Circle × ℝ :=
  (((tubularHomeomorph (endKnot (K := K) side)).symm
      (actualSeamBoundaryPoint G side
        (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z))).1,
    actualSeamRealTime G side
      (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z))

/-- Pull the actual germ back by the original continuous uniformizer. The
actual base-preserving identity removes it from the right side. -/
theorem actualBoundaryCoverEndCircleTime_axis_germ
    (side : Bool) (s : Surface d) (z₀ : Model 4)
    (hz : z₀ ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s))
    (hn : normalProjection z₀ = 0)
    (hseam : uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z₀ ∈
      originalSeamOpen G side)
    (ht : 0 < actualSeamRealTime G side
      (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z₀)) :
    ContMDiffAt 𝓘(ℝ, Model 2) surfaceEndModel ∞
      (actualBoundaryChartEndBaseParameter G side s) (baseCoordinates z₀) ∧
    actualBoundaryCoverEndCircleTime G E nu ell B hB side s =ᶠ[𝓝 z₀]
      (fun z : Model 4 =>
        ((actualBoundaryChartEndBaseParameter G side s (baseCoordinates z)).1,
          ((actualBoundaryChartEndBaseParameter G side s (baseCoordinates z)).2 : ℝ))) := by
  have hn' : normalProjection (normalUniformizingCoordinates nu z₀) = 0 := by
    apply norm_eq_zero.mp
    rw [actualUniformizingCoordinates_normal, NormalCone.coverMap_norm, hn, norm_zero]
  have hg := actualBoundaryChart_activeEnd_base_germ G E nu ell B hB side s
    (normalUniformizingCoordinates nu z₀) hz hn' hseam ht
  refine ⟨?_, ?_⟩
  · simpa only [actualUniformizingCoordinates_base] using hg.1
  · have he := hg.2.comp_tendsto (normalUniformizingCoordinates_continuous nu).continuousAt
    filter_upwards [he] with z hz'
    change (((tubularHomeomorph (endKnot (K := K) side)).symm
        (actualSeamBoundaryPoint G side
          ((actualBoundaryNormalChart G E nu ell B hB s).chart
            (normalUniformizingCoordinates nu z)))).1,
        actualSeamRealTime G side
          ((actualBoundaryNormalChart G E nu ell B hB s).chart
            (normalUniformizingCoordinates nu z))) = _
    simpa only [Function.comp_apply, actualUniformizingCoordinates_base] using hz'

/-- The actual circle/time map itself is smooth at the axis, because of
its actual base germ; smoothness of U_nu at the axis is not asserted. -/
theorem actualBoundaryCoverEndCircleTime_axis_smooth
    (side : Bool) (s : Surface d) (z₀ : Model 4)
    (hz : z₀ ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s))
    (hn : normalProjection z₀ = 0)
    (hseam : uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z₀ ∈
      originalSeamOpen G side)
    (ht : 0 < actualSeamRealTime G side
      (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z₀)) :
    ContMDiffAt 𝓘(ℝ, Model 4) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (actualBoundaryCoverEndCircleTime G E nu ell B hB side s) z₀ := by
  have hg := actualBoundaryCoverEndCircleTime_axis_germ G E nu ell B hB side s z₀ hz hn hseam ht
  have htime : ContMDiffAt 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞
      (fun y => ((actualBoundaryChartEndBaseParameter G side s y).2 : ℝ))
      (baseCoordinates z₀) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (U := seamTimeOpen d) (n := ∞)).contMDiffAt.comp
      (baseCoordinates z₀) hg.1.snd
  have hb : ContMDiffAt 𝓘(ℝ, Model 2) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun y => ((actualBoundaryChartEndBaseParameter G side s y).1,
        ((actualBoundaryChartEndBaseParameter G side s y).2 : ℝ))) (baseCoordinates z₀) :=
    hg.1.fst.prodMk htime
  have hbase := hb.comp z₀ actualBaseCoordinates_smooth.contDiffAt.contMDiffAt
  exact hbase.congr_of_eventuallyEq hg.2

/-- The exact two weights of the actual ambient end correction. -/
def actualBoundaryCoverEndWeight (side : Bool) (s : Surface d) (z : Model 4) : ℝ :=
  actualEndCorrectionCutoff G E side
      (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z) *
    actualEndCorrectionTimeCutoff (actualSeamRealTime G side
      (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z))

/-- The literal original time cutoff evaluated on the actual base parameter. -/
def actualBoundaryCoverEndBaseWeight (side : Bool) (s : Surface d) (y : Model 2) : ℝ :=
  actualEndCorrectionTimeCutoff ((actualBoundaryChartEndBaseParameter G side s y).2 : ℝ)

theorem actualBoundaryCoverEndBaseWeight_smoothAt
    (side : Bool) (s : Surface d) (z₀ : Model 4)
    (hz : z₀ ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s))
    (hn : normalProjection z₀ = 0)
    (hseam : uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z₀ ∈
      originalSeamOpen G side)
    (ht : 0 < actualSeamRealTime G side
      (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z₀)) :
    ContDiffAt ℝ ∞ (actualBoundaryCoverEndBaseWeight G side s) (baseCoordinates z₀) := by
  have hg := actualBoundaryCoverEndCircleTime_axis_germ G E nu ell B hB side s z₀ hz hn hseam ht
  have htime : ContMDiffAt 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞
      (fun y => ((actualBoundaryChartEndBaseParameter G side s y).2 : ℝ))
      (baseCoordinates z₀) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (U := seamTimeOpen d) (n := ∞)).contMDiffAt.comp
      (baseCoordinates z₀) hg.1.snd
  exact actualEndCorrectionTimeCutoff_smooth.contDiffAt.comp (baseCoordinates z₀) htime.contDiffAt

/-- Outside the actual closed spatial support there is a genuine zero germ.
This uses only continuity of the actual cover point, including at the axis. -/
theorem actualBoundaryCoverEndWeight_zero_outside_tsupport
    (side : Bool) (s : Surface d) (z₀ : Model 4)
    (hz : z₀ ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s))
    (hchi : uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z₀ ∉
      tsupport (actualEndCorrectionCutoff G E side)) :
    actualBoundaryCoverEndWeight G E nu ell B hB side s =ᶠ[𝓝 z₀] (0 : Model 4 → ℝ) := by
  have he : actualEndCorrectionCutoff G E side =ᶠ[
      𝓝 (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z₀)]
      (0 : Ambient d → ℝ) := notMem_tsupport_iff_eventuallyEq.mp hchi
  have hc := he.comp_tendsto (actualCoverPoint_continuousAt G E nu ell B hB s z₀ hz)
  filter_upwards [hc] with z hz'
  change actualEndCorrectionCutoff G E side
      (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z) * _ = 0
  change actualEndCorrectionCutoff G E side
      (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z) = 0 at hz'
  rw [hz', zero_mul]

/-- At actual seam times strictly below one half the original time factor
has a zero germ. The equality case is deliberately reserved for the positive
branch, rather than claiming a nonexistent open zero neighborhood there. -/
theorem actualBoundaryCoverEndWeight_zero_before_half
    (side : Bool) (s : Surface d) (z₀ : Model 4)
    (hz : z₀ ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s))
    (hseam : uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z₀ ∈
      originalSeamOpen G side)
    (ht : actualSeamRealTime G side
      (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z₀) < (1 / 2 : ℝ)) :
    actualBoundaryCoverEndWeight G E nu ell B hB side s =ᶠ[𝓝 z₀] (0 : Model 4 → ℝ) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let q := uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z₀
  have htime : ContinuousAt (actualSeamRealTime G side) q :=
    ((actualSeamRealTime_smooth G side q hseam).contMDiffAt
      ((originalSeamOpen G side).isOpen.mem_nhds hseam)).continuousAt
  have hc : ContinuousAt (fun z : Model 4 => actualSeamRealTime G side
      (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z)) z₀ :=
    htime.comp (f := uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s))
      (actualCoverPoint_continuousAt G E nu ell B hB s z₀ hz)
  have he : ∀ᶠ z in 𝓝 z₀, actualSeamRealTime G side
      (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z) < (1 / 2 : ℝ) :=
    hc.preimage_mem_nhds (isOpen_Iio.mem_nhds ht)
  filter_upwards [he] with z hz'
  change _ * actualEndCorrectionTimeCutoff (actualSeamRealTime G side
      (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z)) = 0
  rw [actualEndCorrectionTimeCutoff_zero _ (le_of_lt hz'), mul_zero]

/-- On every positive-time axis neighborhood the SAME spatial/time product
is the actual base-time cutoff. The existing actual closed-end cutoff identity
is reused to remove the spatial factor, without discarding either weight. -/
theorem actualBoundaryCoverEndWeight_axis_positive_germ
    (side : Bool) (s : Surface d) (z₀ : Model 4)
    (hz : z₀ ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s))
    (hn : normalProjection z₀ = 0)
    (hseam : uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z₀ ∈
      originalSeamOpen G side)
    (ht : 0 < actualSeamRealTime G side
      (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z₀)) :
    actualBoundaryCoverEndWeight G E nu ell B hB side s =ᶠ[𝓝 z₀]
      (fun z : Model 4 => actualBoundaryCoverEndBaseWeight G side s (baseCoordinates z)) := by
  have hg := actualBoundaryCoverEndCircleTime_axis_germ G E nu ell B hB side s z₀ hz hn hseam ht
  have hs : ∀ᶠ z in 𝓝 z₀,
      uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z ∈ originalSeamOpen G side :=
    (actualCoverPoint_continuousAt G E nu ell B hB s z₀ hz).preimage_mem_nhds
      ((originalSeamOpen G side).isOpen.mem_nhds hseam)
  filter_upwards [hg.2, hs] with z he hz'
  have htime := congrArg (Prod.snd : Circle × ℝ → ℝ) he
  change actualSeamRealTime G side
      (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z) =
      ((actualBoundaryChartEndBaseParameter G side s (baseCoordinates z)).2 : ℝ) at htime
  change actualEndCorrectionCutoff G E side
      (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z) *
    actualEndCorrectionTimeCutoff (actualSeamRealTime G side
      (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z)) = _
  rw [actualEndCorrectionCutoff_mul_time_on_seam G E side _ hz', htime]
  rfl

/-- Exhaust all actual axis points: outside the spatial closed support, early
actual seam time, or a positive-time circle/base neighborhood. These alternatives
are constructed from the original cutoffs, rather than added as hypotheses. -/
theorem actualBoundaryCoverEndWeight_axis_germ_cases
    (side : Bool) (s : Surface d) (z₀ : Model 4)
    (hz : z₀ ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s))
    (hn : normalProjection z₀ = 0) :
    (actualBoundaryCoverEndWeight G E nu ell B hB side s =ᶠ[𝓝 z₀] (0 : Model 4 → ℝ)) ∨
    (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z₀ ∈ originalSeamOpen G side ∧
      0 < actualSeamRealTime G side
        (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z₀) ∧
      ContMDiffAt 𝓘(ℝ, Model 2) surfaceEndModel ∞
        (actualBoundaryChartEndBaseParameter G side s) (baseCoordinates z₀) ∧
      ContDiffAt ℝ ∞ (actualBoundaryCoverEndBaseWeight G side s) (baseCoordinates z₀) ∧
      actualBoundaryCoverEndCircleTime G E nu ell B hB side s =ᶠ[𝓝 z₀]
        (fun z : Model 4 =>
          ((actualBoundaryChartEndBaseParameter G side s (baseCoordinates z)).1,
            ((actualBoundaryChartEndBaseParameter G side s (baseCoordinates z)).2 : ℝ))) ∧
      actualBoundaryCoverEndWeight G E nu ell B hB side s =ᶠ[𝓝 z₀]
        (fun z : Model 4 => actualBoundaryCoverEndBaseWeight G side s (baseCoordinates z))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let q := uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z₀
  by_cases hchi : q ∈ tsupport (actualEndCorrectionCutoff G E side)
  · have hseam : q ∈ originalSeamOpen G side :=
      ((actualEndCorrectionCutoff_properties G E side).2.2.2 hchi).1
    by_cases htime : actualSeamRealTime G side q < (1 / 2 : ℝ)
    · exact Or.inl (actualBoundaryCoverEndWeight_zero_before_half
        G E nu ell B hB side s z₀ hz hseam htime)
    · have hpos : 0 < actualSeamRealTime G side q := by linarith
      have hg := actualBoundaryCoverEndCircleTime_axis_germ
        G E nu ell B hB side s z₀ hz hn hseam hpos
      exact Or.inr ⟨hseam, hpos, hg.1,
        actualBoundaryCoverEndBaseWeight_smoothAt G E nu ell B hB side s z₀ hz hn hseam hpos,
        hg.2, actualBoundaryCoverEndWeight_axis_positive_germ
          G E nu ell B hB side s z₀ hz hn hseam hpos⟩
  · exact Or.inl (actualBoundaryCoverEndWeight_zero_outside_tsupport
      G E nu ell B hB side s z₀ hz hchi)

/-- The actual original weight product is smooth at every axis point of
every original cover source. This is proved by the actual exhaustive germs. -/
theorem actualBoundaryCoverEndWeight_axis_smooth
    (side : Bool) (s : Surface d) (z₀ : Model 4)
    (hz : z₀ ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s))
    (hn : normalProjection z₀ = 0) :
    ContDiffAt ℝ ∞ (actualBoundaryCoverEndWeight G E nu ell B hB side s) z₀ := by
  rcases actualBoundaryCoverEndWeight_axis_germ_cases G E nu ell B hB side s z₀ hz hn with hzero | hbase
  · exact contDiffAt_const.congr_of_eventuallyEq hzero
  · have hb := hbase.2.2.2.1.comp z₀ actualBaseCoordinates_smooth.contDiffAt
    exact hb.congr_of_eventuallyEq hbase.2.2.2.2.2

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverEndWeightGerm
end
end

/- BEGIN EXACT BODY 4: KnotHolonomy.ContractRevision20261027.NativeActualBoundaryEndLongitudeChart -/
section

/-!
The actual longitude covector in the same B-dependent chart is pulled back
through the original surface seam and its genuine manifold derivative.  Its
base coefficient is smooth on the actual chart/seam domain.  Near each
positive-time end-axis point the actual ambient end one-form equals this
base coefficient as a whole continuous-linear map, on a genuine neighborhood.
The original beta, H, chart, physical radius and complete tangent are kept.
The original radius-preserving cover fixes this coefficient and its base
differential; no smoothness of that cover at the axis is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Family KnotHolonomy.Family.SU2Characters
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261025
open NativeOriginalEndMetricCutoff NativeOriginalSeamMetric
open NativeActualSurfaceOrientationCoefficient
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryNormalCharts NativeActualBoundaryNormalFormConverse
open NativeActualBoundaryAmbientEndMatrix NativeActualBoundaryEndSphereMatrix
open NativeActualRelativeGaugedNormalCharts NativeActualPreferredBaseRestrictedNormalCharts
open NativeActualFinalConeMetricData NativeActualSurfaceProductEndMetric
open NativeActualRelativeAdaptedNormalCharts NativeActualPreferredConeOverlap
open NativeActualNormalEndParameterRegularity NativeActualBoundaryLiftCoordinates
open NativeActualRelativeNormalEndAgreement NativeActualRelativeGaugedNormalFrame
open KnotHolonomy.ContractRevision20261027
open NativeActualBoundaryCoverEndBaseGerm NativeActualAmbientEndLongitude
open NativeActualBoundaryCoverEndCoordinates NativeActualBoundaryCoverNormalResidual
open NativeActualCoverUniformizerCalculus
open NormalCone CompatibleCover SU2HilbertTrace

attribute [local instance] LieRing.ofAssociativeRing


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryEndLongitudeChart

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

private def baseProjectionCLM : Model 4 →L[ℝ] Model 2 :=
  (ContinuousLinearMap.fst ℝ (Model 2) (Model 2)).comp
    originalFourCoordinateSplit.toContinuousLinearMap

private theorem baseProjectionCLM_apply (z : Model 4) :
    baseProjectionCLM z = baseCoordinates z := by
  change (originalFourCoordinateSplit z).1 = baseCoordinates z
  exact (actualBaseCoordinates_eq_originalSplit z).symm

private def baseCircle (side : Bool) (s : Surface d) (y : Model 2) : Circle :=
  (actualBoundaryChartEndBaseParameter G side s y).1

private def circleMatrix (side : Bool) : TangentMatrixForm (𝓡 1) (M := Circle) :=
  fun c => (actualBoundaryLongitudeCovector nu ell B hB side c).smulRight H

private def baseDomain (side : Bool) (s : Surface d) : Set (Model 2) :=
  (fixedSurfaceChart G s).target ∩
    (fixedSurfaceChart G s).symm ⁻¹' (actualSurfaceSeamHomeomorph G side).target

private theorem baseDomain_isOpen (side : Bool) (s : Surface d) :
    IsOpen (baseDomain G side s) := by
  letI := G.surfaceCharts
  exact (continuousOn_extChartAt_symm (I := 𝓡 2) s).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓡 2) s)
    (actualSurfaceSeamHomeomorph G side).open_target

private theorem baseCircle_contMDiffAt (side : Bool) (s : Surface d) (y : Model 2)
    (hy : y ∈ baseDomain G side s) :
    ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 1) ∞ (baseCircle G side s) y :=
  (actualBoundaryChartEndBaseParameter_contMDiffAt G side s y hy.1 hy.2).fst

private theorem baseCircle_contMDiffOn (side : Bool) (s : Surface d) :
    ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 1) ∞ (baseCircle G side s)
      (baseDomain G side s) :=
  fun y hy => (baseCircle_contMDiffAt G side s y hy).contMDiffWithinAt

private theorem baseMatrix_contDiffOn (side : Bool) (s : Surface d) :
    ContDiffOn ℝ ∞
      (coordinatePullback (𝓡 1) (circleMatrix nu ell B hB side) (baseCircle G side s))
      (baseDomain G side s) := by
  have hβ : ContMDiff (𝓡 1).tangent 𝓘(ℝ, Matrix2) ∞
      (fun v : TangentBundle (𝓡 1) Circle => circleMatrix nu ell B hB side v.proj v.2) :=
    (actualBoundaryLongitudeCovector_evaluation_smooth nu ell B hB side).smul
      contMDiff_const
  have hp := manifoldPullback_contMDiffOn 𝓘(ℝ, Model 2) (𝓡 1)
    (circleMatrix nu ell B hB side) (baseCircle G side s)
    (baseDomain_isOpen G side s) (baseCircle_contMDiffOn G side s)
    (t := univ) (fun _ _ => mem_univ _) hβ.contMDiffOn
  apply contDiffOn_clm_apply.mpr
  intro v
  have hv : ContMDiff 𝓘(ℝ, Model 2) (𝓘(ℝ, Model 2)).tangent ∞
      (fun y : Model 2 =>
        (⟨y, (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v⟩ :
          TangentBundle 𝓘(ℝ, Model 2) (Model 2))) := by
    apply contMDiff_vectorSpace_iff_contDiff.mpr
    change ContDiff ℝ ∞ (fun _ : Model 2 => v)
    exact contDiff_const
  exact (hp.comp hv.contMDiffOn (fun _ hy => hy)).contDiffOn

/-- The literal beta dc H base covector, composed with the original ordered
base projection. Both the circle and its derivative are the actual originals. -/
def actualBoundaryChartEndLongitudeMatrix (side : Bool) (s : Surface d) (z : Model 4) :
    Model 4 →L[ℝ] Matrix2 :=
  (coordinatePullback (𝓡 1) (circleMatrix nu ell B hB side)
    (baseCircle G side s) (baseCoordinates z)).comp baseProjectionCLM

theorem actualBoundaryChartEndLongitudeMatrix_apply
    (side : Bool) (s : Surface d) (z v : Model 4) :
    actualBoundaryChartEndLongitudeMatrix G nu ell B hB side s z v =
      actualBoundaryLongitudeCovector nu ell B hB side
        (actualBoundaryChartEndBaseParameter G side s (baseCoordinates z)).1
        (mfderiv 𝓘(ℝ, Model 2) (𝓡 1)
          (fun y : Model 2 => (actualBoundaryChartEndBaseParameter G side s y).1)
          (baseCoordinates z)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm
            (baseCoordinates v))) • H := by
  change (coordinatePullback (𝓡 1) (circleMatrix nu ell B hB side)
    (baseCircle G side s) (baseCoordinates z)) (baseProjectionCLM v) = _
  rw [baseProjectionCLM_apply]
  rfl

theorem actualBoundaryChartEndLongitudeMatrix_su2
    (side : Bool) (s : Surface d) (z v : Model 4) :
    actualBoundaryChartEndLongitudeMatrix G nu ell B hB side s z v ∈ su2 := by
  rw [actualBoundaryChartEndLongitudeMatrix_apply]
  exact su2.smul_mem _ H_mem_su2

theorem actualBoundaryChartEndLongitudeMatrix_conjugates
    (side : Bool) (s : Surface d) (z v : Model 4) (w : N2) :
    (killingGauge ell w : Matrix2) *
        actualBoundaryChartEndLongitudeMatrix G nu ell B hB side s z v *
        (((killingGauge ell w)⁻¹ : SU2) : Matrix2) =
      actualBoundaryChartEndLongitudeMatrix G nu ell B hB side s z v := by
  rw [actualBoundaryChartEndLongitudeMatrix_apply, Matrix.mul_smul, Matrix.smul_mul,
    killingGauge_conjugates_H]

/-- Every original off-axis point and tangent is retained. This uses only
the actual base and base-differential invariance of the original cover. -/
theorem actualBoundaryChartEndLongitudeMatrix_originalCover_pullback
    (side : Bool) (s : Surface d) (z v : Model 4) (hn : normalProjection z ≠ 0) :
    actualBoundaryChartEndLongitudeMatrix G nu ell B hB side s
        (normalUniformizingCoordinates nu z)
        (fderiv ℝ (normalUniformizingCoordinates nu) z v) =
      actualBoundaryChartEndLongitudeMatrix G nu ell B hB side s z v := by
  rw [actualBoundaryChartEndLongitudeMatrix_apply,
    actualBoundaryChartEndLongitudeMatrix_apply, actualUniformizingCoordinates_base,
    actualOriginalCoverFDerivBase nu z v hn]

/-- Smoothness holds on the actual surface-chart/seam domain; it is not an
assumed extension of an arbitrary covector through the branched cover. -/
theorem actualBoundaryChartEndLongitudeMatrix_contDiffOn
    (side : Bool) (s : Surface d) :
    ContDiffOn ℝ ∞ (actualBoundaryChartEndLongitudeMatrix G nu ell B hB side s)
      {z : Model 4 | baseCoordinates z ∈ (fixedSurfaceChart G s).target ∧
        (fixedSurfaceChart G s).symm (baseCoordinates z) ∈
          (actualSurfaceSeamHomeomorph G side).target} := by
  change ContDiffOn ℝ ∞
    (fun z : Model 4 => (coordinatePullback (𝓡 1) (circleMatrix nu ell B hB side)
      (baseCircle G side s) (baseCoordinates z)).comp baseProjectionCLM)
    {z : Model 4 | baseCoordinates z ∈ baseDomain G side s}
  have hp : ContDiffOn ℝ ∞
      (fun z : Model 4 => coordinatePullback (𝓡 1) (circleMatrix nu ell B hB side)
        (baseCircle G side s) (baseProjectionCLM z))
      {z : Model 4 | baseCoordinates z ∈ baseDomain G side s} :=
    (baseMatrix_contDiffOn G nu ell B hB side s).comp baseProjectionCLM.contDiff.contDiffOn
      (fun z hz => by
        change baseCoordinates z ∈ baseDomain G side s at hz
        rw [baseProjectionCLM_apply]
        exact hz)
  have hc := hp.clm_comp (show ContDiffOn ℝ ∞ (fun _ : Model 4 => baseProjectionCLM)
    {z : Model 4 | baseCoordinates z ∈ baseDomain G side s} from contDiffOn_const)
  simpa only [baseProjectionCLM_apply] using hc

private theorem baseMatrix_eq_coordinatePullback
    (side : Bool) (s : Surface d) (z : Model 4)
    (hy : baseCoordinates z ∈ baseDomain G side s) :
    actualBoundaryChartEndLongitudeMatrix G nu ell B hB side s z =
      coordinatePullback (𝓡 1) (circleMatrix nu ell B hB side)
        (fun x : Model 4 => baseCircle G side s (baseCoordinates x)) z := by
  have h := coordinatePullback_comp (𝓡 1) (circleMatrix nu ell B hB side)
    (baseCircle G side s) baseProjectionCLM z
    (by simpa only [baseProjectionCLM_apply] using
      (baseCircle_contMDiffAt G side s (baseCoordinates z) hy).mdifferentiableAt (by simp))
    baseProjectionCLM.differentiableAt
  have he : baseCircle G side s ∘ (baseProjectionCLM : Model 4 → Model 2) =
      (fun x : Model 4 => baseCircle G side s (baseCoordinates x)) := by
    funext x
    exact congrArg (baseCircle G side s) (baseProjectionCLM_apply x)
  rw [he] at h
  change (coordinatePullback (𝓡 1) (circleMatrix nu ell B hB side)
    (baseCircle G side s) (baseCoordinates z)).comp baseProjectionCLM = _
  simpa only [pullbackForm, ContinuousLinearMap.fderiv, baseProjectionCLM_apply] using h.symm

variable (E : FramedSU2Bundle.{u} d G)

/-- The actual nested ambient pullback is the actual circle pullback in the
same B-chart. Every derivative here is the original manifold derivative. -/
theorem actualAmbientEndLongitudeMatrix_chart_as_circle
    (side : Bool) (s : Surface d) (z : Model 4)
    (hz : z ∈ (actualBoundaryNormalChart G E nu ell B hB s).chart.source)
    (hseam : (actualBoundaryNormalChart G E nu ell B hB s).chart z ∈ originalSeamOpen G side)
    (htube : actualSeamBoundaryPoint G side
      ((actualBoundaryNormalChart G E nu ell B hB s).chart z) ∈
        (tubularHomeomorph (endKnot (K := K) side)).target) :
    letI := G.ambientCharts
    coordinatePullback (𝓡 4) (actualAmbientEndLongitudeMatrix G nu ell B hB side)
        (actualBoundaryNormalChart G E nu ell B hB s).chart z =
      coordinatePullback (𝓡 1) (fun c =>
        (actualBoundaryLongitudeCovector nu ell B hB side c).smulRight H)
        (fun x : Model 4 =>
          ((tubularHomeomorph (endKnot (K := K) side)).symm
            (actualSeamBoundaryPoint G side
              ((actualBoundaryNormalChart G E nu ell B hB s).chart x))).1) z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := actualBoundaryNormalChart G E nu ell B hB s
  let P := actualSeamBoundaryPoint G side
  let T := (tubularHomeomorph (endKnot (K := K) side)).symm
  have hc : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) C.chart z :=
    (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt (𝓡 4) (𝓡 3) P (C.chart z) :=
    ((actualSeamBoundaryPoint_smooth G side _ hseam).contMDiffAt
      ((originalSeamOpen G side).isOpen.mem_nhds hseam)).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt (𝓡 3) sourceModel T (P (C.chart z)) :=
    ((tubularHomeomorph_contMDiffOn_symm (endKnot (K := K) side) _ htube).contMDiffAt
      ((tubularHomeomorph (endKnot (K := K) side)).open_target.mem_nhds htube)).mdifferentiableAt
        (by simp)
  apply ContinuousLinearMap.ext
  intro v
  rw [coordinatePullback_apply, actualAmbientEndLongitudeMatrix_apply,
    coordinatePullback_apply]
  change actualBoundaryLongitudeCovector nu ell B hB side (T (P (C.chart z))).1
      (mfderiv (𝓡 3) sourceModel T (P (C.chart z))
        (mfderiv (𝓡 4) (𝓡 3) P (C.chart z)
          (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)))).1 • H =
    actualBoundaryLongitudeCovector nu ell B hB side (T (P (C.chart z))).1
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 1) (Prod.fst ∘ (T ∘ (P ∘ C.chart))) z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) • H
  rw [mfderiv_comp z mdifferentiableAt_fst (hi.comp z (hp.comp z hc)),
    mfderiv_comp z hi (hp.comp z hc), mfderiv_comp z hp hc, mfderiv_fst]
  rfl

private theorem axisParameters (side : Bool) (s : Surface d) (z₀ : Model 4)
    (hz : z₀ ∈ (actualBoundaryNormalChart G E nu ell B hB s).chart.source)
    (hn : normalProjection z₀ = 0)
    (hseam : (actualBoundaryNormalChart G E nu ell B hB s).chart z₀ ∈ originalSeamOpen G side)
    (ht : 0 < actualSeamRealTime G side
      ((actualBoundaryNormalChart G E nu ell B hB s).chart z₀)) :
    baseCoordinates z₀ ∈ baseDomain G side s ∧
      ∃ (c : Circle) (t : EndTime),
        (actualBoundaryNormalChart G E nu ell B hB s).chart z₀ =
          originalEndWithZero d side (endKnot (K := K) side c, t) := by
  let C := actualBoundaryNormalChart G E nu ell B hB s
  let q := C.chart z₀
  let a := (originalSeamHomeomorph G side).symm q
  have hq : originalSeamMap d side a = q :=
    (originalSeamHomeomorph G side).right_inv
      (by rw [originalSeamHomeomorph_target]; exact hseam)
  have hsurf : q ∈ range (surfaceMap d) := by
    apply (C.surface_iff z₀ hz).mpr
    apply (originalFourCoordinateSplit_normal_zero_iff z₀).mp
    rw [← actualNormalProjection_eq_originalSplit]
    exact hn
  have hk : a.1 ∈ range (endKnot (K := K) side) := by
    have hs : a ∈ originalSeamMap d side ⁻¹' range (surfaceMap d) := by
      change originalSeamMap d side a ∈ range (surfaceMap d)
      rw [hq]
      exact hsurf
    rw [original_seam_surface_preimage G side] at hs
    exact hs
  obtain ⟨c, hc⟩ := hk
  have ht' : 0 < (a.2 : ℝ) := ht
  let t : EndTime := ⟨(a.2 : ℝ), le_of_lt ht'⟩
  have htime : seamTimeOfEndTime d t = a.2 := Subtype.ext rfl
  have he : q = originalEndWithZero d side (endKnot (K := K) side c, t) := by
    rw [← originalSeamMap_nonnegative_time d side (endKnot (K := K) side c, t), htime, hc]
    exact hq.symm
  have hp : surfaceMap d (originalEndSurfacePoint d side c t) ∈ C.chart.target := by
    rw [originalEndSurfacePoint_surfaceMap, ← he]
    exact C.chart.map_source hz
  have hp' := actualFinalNormalChart_target_subset_preferred G s
    ((actualBoundaryNormalChart_target G E nu ell B hB s _).mp hp).1
  have hu := actualPreferredRestrictedNormalChart_target_subset G s hp'
  have hb := ((actualRelativeGaugedChart_surface_target_iff G s
    (originalEndSurfacePoint d side c t)).mp hu).2
  have hi := actualBoundaryChart_originalEnd_inverse_coordinates
    G E nu ell B hB side s c t hp (0 : N2)
      (by simpa only [norm_zero] using tubeRadius_pos (endKnot (K := K) side))
  rw [tubeMap_zero, ← he, C.chart.left_inv hz] at hi
  have hzbase : baseCoordinates z₀ = fixedSurfaceChart G s (originalEndSurfacePoint d side c t) := by
    rw [actualBaseCoordinates_eq_originalSplit]
    have hzsplit : z₀ = originalFourCoordinateSplit.symm
        (fixedSurfaceChart G s (originalEndSurfacePoint d side c t), 0) := by
      simpa only [map_zero] using hi
    rw [hzsplit, originalFourCoordinateSplit.apply_symm_apply]
  refine ⟨?_, c, t, he⟩
  rw [hzbase]
  refine ⟨(fixedSurfaceChart G s).map_source hb, ?_⟩
  change (fixedSurfaceChart G s).symm
      (fixedSurfaceChart G s (originalEndSurfacePoint d side c t)) ∈
        (actualSurfaceSeamHomeomorph G side).target
  rw [(fixedSurfaceChart G s).left_inv hb, actualSurfaceSeamHomeomorph_target]
  exact ⟨(c, seamTimeOfEndTime d t), originalSurfaceSeam_nonnegative_time G side c t⟩

/-- Actual smooth beta dc H and equality of the complete original end matrix
on a neighborhood of EVERY positive-time B-chart axis point. The proof uses
the original source and tube domains and differentiates a genuine map germ. -/
theorem actualAmbientEndMatrix_chart_longitude_axis_germ
    (omega : ℝ) (side : Bool) (s : Surface d) (z₀ : Model 4)
    (hz : z₀ ∈ (actualBoundaryNormalChart G E nu ell B hB s).chart.source)
    (hn : normalProjection z₀ = 0)
    (hseam : (actualBoundaryNormalChart G E nu ell B hB s).chart z₀ ∈ originalSeamOpen G side)
    (ht : 0 < actualSeamRealTime G side
      ((actualBoundaryNormalChart G E nu ell B hB s).chart z₀)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContDiffAt ℝ ∞ (actualBoundaryChartEndLongitudeMatrix G nu ell B hB side s) z₀ ∧
    (fun z : Model 4 => coordinatePullback (𝓡 4)
      (actualAmbientEndMatrix G E nu ell B hB omega side)
      (actualBoundaryNormalChart G E nu ell B hB s).chart z) =ᶠ[𝓝 z₀]
      (actualBoundaryChartEndLongitudeMatrix G nu ell B hB side s) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := actualBoundaryNormalChart G E nu ell B hB s
  let P := actualSeamBoundaryPoint G side
  let T := (tubularHomeomorph (endKnot (K := K) side)).symm
  obtain ⟨hy, c, t, he⟩ := axisParameters G nu ell B hB E side s z₀ hz hn hseam ht
  have hbcont : Continuous (baseCoordinates : Model 4 → Model 2) := by
    have heq : (baseCoordinates : Model 4 → Model 2) = baseProjectionCLM :=
      funext (fun z => (baseProjectionCLM_apply z).symm)
    rw [heq]
    exact baseProjectionCLM.continuous
  have hdom : ∀ᶠ z in 𝓝 z₀, baseCoordinates z ∈ baseDomain G side s :=
    hbcont.continuousAt.preimage_mem_nhds ((baseDomain_isOpen G side s).mem_nhds hy)
  have hsmooth : ContDiffAt ℝ ∞
      (actualBoundaryChartEndLongitudeMatrix G nu ell B hB side s) z₀ :=
    (actualBoundaryChartEndLongitudeMatrix_contDiffOn G nu ell B hB side s z₀ hy).contDiffAt hdom
  refine ⟨hsmooth, ?_⟩
  have hc : ContinuousAt C.chart z₀ :=
    (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hz)).continuousAt
  have hp : ContinuousAt P (C.chart z₀) :=
    ((actualSeamBoundaryPoint_smooth G side _ hseam).contMDiffAt
      ((originalSeamOpen G side).isOpen.mem_nhds hseam)).continuousAt
  have hpoint : P (C.chart z₀) = endKnot (K := K) side c := by
    change actualSeamBoundaryPoint G side (C.chart z₀) = _
    rw [he, actualSeamBoundaryPoint_end]
  have htarget : P (C.chart z₀) ∈ (tubularHomeomorph (endKnot (K := K) side)).target := by
    rw [hpoint]
    exact actualBoundarySphereCollar_subset_tube nu ell B hB side
      (actualBoundarySphereCollar_contains_knot nu ell B hB side ⟨c, rfl⟩)
  have htube : ∀ᶠ z in 𝓝 z₀,
      P (C.chart z) ∈ (tubularHomeomorph (endKnot (K := K) side)).target :=
    (hp.comp hc).preimage_mem_nhds
      ((tubularHomeomorph (endKnot (K := K) side)).open_target.mem_nhds htarget)
  have hseam' : ∀ᶠ z in 𝓝 z₀, C.chart z ∈ originalSeamOpen G side :=
    hc.preimage_mem_nhds ((originalSeamOpen G side).isOpen.mem_nhds hseam)
  have hA : ∀ᶠ z in 𝓝 z₀,
      actualAmbientEndMatrix G E nu ell B hB omega side (C.chart z) =
        actualAmbientEndLongitudeMatrix G nu ell B hB side (C.chart z) := by
    have h := actualAmbientEndMatrix_longitude_originalEnd_axis_germ
      G E nu ell B hB omega side c t
    rw [← he] at h
    exact hc.preimage_mem_nhds h
  have hmap : (fun z : Model 4 => (T (P (C.chart z))).1) =ᶠ[𝓝 z₀]
      (fun z : Model 4 => baseCircle G side s (baseCoordinates z)) := by
    filter_upwards [(actualBoundaryChart_activeEnd_base_germ
      G E nu ell B hB side s z₀ hz hn hseam ht).2] with z hz'
    exact congrArg Prod.fst hz'
  filter_upwards [hA, hmap.eventuallyEq_nhds, hdom, htube, hseam',
    C.chart.open_source.mem_nhds hz] with z hAz hmz hyz htz hsz hcz
  calc
    coordinatePullback (𝓡 4) (actualAmbientEndMatrix G E nu ell B hB omega side) C.chart z =
        coordinatePullback (𝓡 4) (actualAmbientEndLongitudeMatrix G nu ell B hB side) C.chart z := by
      unfold coordinatePullback
      rw [hAz]
    _ = coordinatePullback (𝓡 1) (circleMatrix nu ell B hB side)
        (fun x : Model 4 => (T (P (C.chart x))).1) z :=
      actualAmbientEndLongitudeMatrix_chart_as_circle G nu ell B hB E side s z hcz hsz htz
    _ = coordinatePullback (𝓡 1) (circleMatrix nu ell B hB side)
        (fun x : Model 4 => baseCircle G side s (baseCoordinates x)) z :=
      coordinatePullback_congr_of_eventuallyEq (𝓡 1) (circleMatrix nu ell B hB side) hmz
    _ = actualBoundaryChartEndLongitudeMatrix G nu ell B hB side s z :=
      (baseMatrix_eq_coordinatePullback G nu ell B hB side s z hyz).symm

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryEndLongitudeChart
end
end

/- BEGIN EXACT BODY 5: KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverEndExtension -/
section

/-!
The actual end summand of the SAME reference connection, on every original
B-dependent uniformizing source. Off the axis the coefficient is its genuine
manifold pullback conjugated by the original killing gauge. On the axis it is
the actual beta dc H form. The original spatial and temporal cutoff product
multiplies BOTH branches. Its actual zero/positive-time germs make this a
smooth su(2)-valued coefficient across the entire axis, including time 1/2.

No arbitrary smooth pullback through the branched uniformizer is assumed.
The full reference coefficient, native CoverConnectionCondition, common Raw
GeometryConditions, and analytic admission are separate constructions.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Family.SU2Characters
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261025
open NativeOriginalEndMetricCutoff NativeOriginalSeamMetric
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryNormalCharts NativeActualBoundaryAmbientEndMatrix
open NativeActualEndCorrectionCutoff NativeActualBoundaryLiftCoordinates
open NativeActualRelativeAdaptedNormalCharts NativeActualPreferredConeOverlap
open NativeActualPreferredBaseRestrictedNormalCharts
open KnotHolonomy.ContractRevision20261027
open NativeActualBoundaryEndLongitudeChart NativeActualBoundaryCoverEndWeightGerm
open NormalCone CompatibleCover

attribute [local instance] LieRing.ofAssociativeRing


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverEndExtension

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B) (omega : ℝ)

private def actualEndPullback (side : Bool) (s : Surface d) (z : Model 4) :
    Model 4 →L[ℝ] Matrix2 := by
  letI := G.ambientCharts
  exact coordinatePullback (𝓡 4) (actualAmbientEndMatrix G E nu ell B hB omega side)
    (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s)) z

/-- Literal conjugation of the actual end form pulled through the actual
uniformizing map. No gauge derivative is included in this end summand. -/
def actualBoundaryCoverOffAxisEndMatrix (side : Bool) (s : Surface d) (z : Model 4) :
    Model 4 →L[ℝ] Matrix2 :=
  let g := killingGauge ell (normalProjection z)
  let R := (mulRightLinearMap (Fin 2) ℝ ((g⁻¹ : SU2) : Matrix2)).toContinuousLinearMap
  let L := (mulLeftLinearMap (Fin 2) ℝ (g : Matrix2)).toContinuousLinearMap
  R.comp (L.comp (actualEndPullback G E nu ell B hB omega side s z))

theorem actualBoundaryCoverOffAxisEndMatrix_apply
    (side : Bool) (s : Surface d) (z v : Model 4) :
    letI := G.ambientCharts
    actualBoundaryCoverOffAxisEndMatrix G E nu ell B hB omega side s z v =
      (killingGauge ell (normalProjection z) : Matrix2) *
        coordinatePullback (𝓡 4) (actualAmbientEndMatrix G E nu ell B hB omega side)
          (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s)) z v *
        (((killingGauge ell (normalProjection z))⁻¹ : SU2) : Matrix2) := by
  letI := G.ambientCharts
  rfl

/-- The exact original chi times tau multiplies the actual end matrix on
both branches. Its axis value is the SAME physical longitude form. -/
def actualBoundaryCoverEndMatrix (side : Bool) (s : Surface d) (z : Model 4) :
    Model 4 →L[ℝ] Matrix2 := by
  classical
  exact actualBoundaryCoverEndWeight G E nu ell B hB side s z •
    (if normalProjection z = 0 then
      actualBoundaryChartEndLongitudeMatrix G nu ell B hB side s z
    else actualBoundaryCoverOffAxisEndMatrix G E nu ell B hB omega side s z)

/-- Every original off-axis point and tangent retains the exact two weights,
the original manifold pullback, and the original killing-gauge direction. -/
theorem actualBoundaryCoverEndMatrix_offAxis
    (side : Bool) (s : Surface d) (z v : Model 4) (hn : normalProjection z ≠ 0) :
    letI := G.ambientCharts
    actualBoundaryCoverEndMatrix G E nu ell B hB omega side s z v =
      actualBoundaryCoverEndWeight G E nu ell B hB side s z •
        ((killingGauge ell (normalProjection z) : Matrix2) *
          coordinatePullback (𝓡 4) (actualAmbientEndMatrix G E nu ell B hB omega side)
            (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s)) z v *
          (((killingGauge ell (normalProjection z))⁻¹ : SU2) : Matrix2)) := by
  letI := G.ambientCharts
  classical
  simp only [actualBoundaryCoverEndMatrix, if_neg hn, ContinuousLinearMap.smul_apply,
    actualBoundaryCoverOffAxisEndMatrix_apply]

/-- The complete patched matrix has the original su(2) range, even at points
outside the chart domain. No regularity of an arbitrary outside value is used. -/
theorem actualBoundaryCoverEndMatrix_su2
    (side : Bool) (s : Surface d) (z v : Model 4) :
    actualBoundaryCoverEndMatrix G E nu ell B hB omega side s z v ∈ su2 := by
  letI := G.ambientCharts
  classical
  by_cases hn : normalProjection z = 0
  · simp only [actualBoundaryCoverEndMatrix, if_pos hn, ContinuousLinearMap.smul_apply]
    exact su2.smul_mem _ (actualBoundaryChartEndLongitudeMatrix_su2 G nu ell B hB side s z v)
  · rw [actualBoundaryCoverEndMatrix_offAxis G E nu ell B hB omega side s z v hn]
    apply su2.smul_mem
    apply su2_conjugation_mem
    exact coordinatePullback_mem_su2 (𝓡 4)
      (actualAmbientEndMatrix G E nu ell B hB omega side)
      (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s)) z v
      (actualAmbientEndMatrix_su2 G E nu ell B hB omega side _)

private theorem originalCover_fixes_axis (z : Model 4) (hn : normalProjection z = 0) :
    normalUniformizingCoordinates nu z = z := by
  have hn' : normalProjection (normalUniformizingCoordinates nu z) = 0 := by
    apply norm_eq_zero.mp
    rw [actualUniformizingCoordinates_normal, NormalCone.coverMap_norm, hn, norm_zero]
  apply originalFourCoordinateSplit.injective
  apply Prod.ext
  · exact (actualBaseCoordinates_eq_originalSplit (normalUniformizingCoordinates nu z)).symm.trans
      ((actualUniformizingCoordinates_base nu z).trans (actualBaseCoordinates_eq_originalSplit z))
  · exact (actualNormalProjection_eq_originalSplit (normalUniformizingCoordinates nu z)).symm.trans
      (hn'.trans (hn.symm.trans (actualNormalProjection_eq_originalSplit z)))

private theorem patch_zero_of_weight_germ (side : Bool) (s : Surface d) (z₀ : Model 4)
    (hw : actualBoundaryCoverEndWeight G E nu ell B hB side s =ᶠ[𝓝 z₀]
      (0 : Model 4 → ℝ)) :
    actualBoundaryCoverEndMatrix G E nu ell B hB omega side s =ᶠ[𝓝 z₀]
      (0 : Model 4 → Model 4 →L[ℝ] Matrix2) := by
  classical
  filter_upwards [hw] with z hz
  change actualBoundaryCoverEndWeight G E nu ell B hB side s z = 0 at hz
  change actualBoundaryCoverEndWeight G E nu ell B hB side s z •
    (if normalProjection z = 0 then
      actualBoundaryChartEndLongitudeMatrix G nu ell B hB side s z
    else actualBoundaryCoverOffAxisEndMatrix G E nu ell B hB omega side s z) = 0
  rw [hz]
  exact zero_smul ℝ
    (if normalProjection z = 0 then
      actualBoundaryChartEndLongitudeMatrix G nu ell B hB side s z
    else actualBoundaryCoverOffAxisEndMatrix G E nu ell B hB omega side s z :
      Model 4 →L[ℝ] Matrix2)

/-- At every actual positive-time axis point the complete patched end
coefficient has a genuine smooth longitude germ. The off-axis equality uses
only the actual chain rule where the original uniformizer is differentiable. -/
theorem actualBoundaryCoverEndMatrix_axis_positive_germ
    (side : Bool) (s : Surface d) (z₀ : Model 4)
    (hz : z₀ ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s))
    (hn : normalProjection z₀ = 0)
    (hseam : uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z₀ ∈
      originalSeamOpen G side)
    (ht : 0 < actualSeamRealTime G side
      (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z₀)) :
    ContDiffAt ℝ ∞ (actualBoundaryChartEndLongitudeMatrix G nu ell B hB side s) z₀ ∧
    actualBoundaryCoverEndMatrix G E nu ell B hB omega side s =ᶠ[𝓝 z₀]
      (fun z : Model 4 => actualBoundaryCoverEndWeight G E nu ell B hB side s z •
        actualBoundaryChartEndLongitudeMatrix G nu ell B hB side s z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  let C := actualBoundaryNormalChart G E nu ell B hB s
  have hfix := originalCover_fixes_axis nu z₀ hn
  have hz' : z₀ ∈ C.chart.source := by
    have h : normalUniformizingCoordinates nu z₀ ∈ C.chart.source := hz
    rwa [hfix] at h
  have hq : uniformizingMap G nu C z₀ = C.chart z₀ := by
    change C.chart (normalUniformizingCoordinates nu z₀) = C.chart z₀
    rw [hfix]
  have hs' : C.chart z₀ ∈ originalSeamOpen G side := by
    have h : uniformizingMap G nu C z₀ ∈ originalSeamOpen G side := hseam
    rwa [hq] at h
  have ht' : 0 < actualSeamRealTime G side (C.chart z₀) := by
    have h : 0 < actualSeamRealTime G side (uniformizingMap G nu C z₀) := ht
    rwa [hq] at h
  have hg := actualAmbientEndMatrix_chart_longitude_axis_germ
    G nu ell B hB E omega side s z₀ hz' hn hs' ht'
  refine ⟨hg.1, ?_⟩
  have hu : Tendsto (normalUniformizingCoordinates nu) (𝓝 z₀) (𝓝 z₀) := by
    have h := (normalUniformizingCoordinates_continuous nu).continuousAt (x := z₀)
    change Tendsto (normalUniformizingCoordinates nu) (𝓝 z₀)
      (𝓝 (normalUniformizingCoordinates nu z₀)) at h
    rwa [hfix] at h
  have he := hg.2.comp_tendsto hu
  filter_upwards [he, (uniformizingSource_isOpen G nu C).mem_nhds hz] with z hez hsz
  have hAz : coordinatePullback (𝓡 4) (actualAmbientEndMatrix G E nu ell B hB omega side)
      C.chart (normalUniformizingCoordinates nu z) =
        actualBoundaryChartEndLongitudeMatrix G nu ell B hB side s
          (normalUniformizingCoordinates nu z) := hez
  by_cases hnz : normalProjection z = 0
  · simp only [actualBoundaryCoverEndMatrix, if_pos hnz]
  · apply ContinuousLinearMap.ext
    intro v
    have hc : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) C.chart
        (normalUniformizingCoordinates nu z) :=
      (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hsz)).mdifferentiableAt (by simp)
    have hp := coordinatePullback_comp (𝓡 4)
      (actualAmbientEndMatrix G E nu ell B hB omega side) C.chart
      (normalUniformizingCoordinates nu) z hc
      ((normalUniformizingCoordinates_contDiffAt nu hnz).differentiableAt (by simp))
    have hval : coordinatePullback (𝓡 4)
        (actualAmbientEndMatrix G E nu ell B hB omega side) (uniformizingMap G nu C) z v =
          actualBoundaryChartEndLongitudeMatrix G nu ell B hB side s z v := by
      calc
        _ = (coordinatePullback (𝓡 4)
            (actualAmbientEndMatrix G E nu ell B hB omega side) C.chart
            (normalUniformizingCoordinates nu z))
              (fderiv ℝ (normalUniformizingCoordinates nu) z v) :=
          congrArg (fun L : Model 4 →L[ℝ] Matrix2 => L v) hp
        _ = actualBoundaryChartEndLongitudeMatrix G nu ell B hB side s
              (normalUniformizingCoordinates nu z)
              (fderiv ℝ (normalUniformizingCoordinates nu) z v) := by rw [hAz]
        _ = _ := actualBoundaryChartEndLongitudeMatrix_originalCover_pullback
          G nu ell B hB side s z v hnz
    rw [actualBoundaryCoverEndMatrix_offAxis G E nu ell B hB omega side s z v hnz]
    rw [hval, actualBoundaryChartEndLongitudeMatrix_conjugates]
    rfl

/-- Smoothness at EVERY original axis point follows from the actual
exhaustive cutoff germs. The time threshold 1/2 is in the positive branch. -/
theorem actualBoundaryCoverEndMatrix_axis_smooth
    (side : Bool) (s : Surface d) (z₀ : Model 4)
    (hz : z₀ ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s))
    (hn : normalProjection z₀ = 0) :
    ContDiffAt ℝ ∞ (actualBoundaryCoverEndMatrix G E nu ell B hB omega side s) z₀ := by
  rcases actualBoundaryCoverEndWeight_axis_germ_cases G E nu ell B hB side s z₀ hz hn with
    hzero | hpositive
  · exact contDiffAt_const.congr_of_eventuallyEq
      (patch_zero_of_weight_germ G E nu ell B hB omega side s z₀ hzero)
  · have hg := actualBoundaryCoverEndMatrix_axis_positive_germ
      G E nu ell B hB omega side s z₀ hz hn hpositive.1 hpositive.2.1
    have hw := actualBoundaryCoverEndWeight_axis_smooth G E nu ell B hB side s z₀ hz hn
    exact (hw.smul hg.1).congr_of_eventuallyEq hg.2

private def offAxisSeamDomain (side : Bool) (s : Surface d) : Set (Model 4) :=
  (uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s) ∩
    {z | normalProjection z ≠ 0}) ∩
      (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s)) ⁻¹'
        originalSeamOpen G side

private theorem offAxisSeamDomain_isOpen (side : Bool) (s : Surface d) :
    IsOpen (offAxisSeamDomain G E nu ell B hB side s) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := actualBoundaryNormalChart G E nu ell B hB s
  have hdom : IsOpen (uniformizingSource G nu C ∩ {z | normalProjection z ≠ 0}) :=
    (uniformizingSource_isOpen G nu C).inter
      (isOpen_ne_fun normalProjection.continuous continuous_const)
  have hcont : ContinuousOn (uniformizingMap G nu C)
      (uniformizingSource G nu C ∩ {z | normalProjection z ≠ 0}) := by
    intro z hz
    exact (uniformizingMap_contMDiffAt G nu C hz.1 hz.2).continuousAt.continuousWithinAt
  exact hcont.isOpen_inter_preimage hdom (originalSeamOpen G side).isOpen

private theorem actualEndPullback_contDiffOn (hnu : nu ≠ 0)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) (side : Bool) (s : Surface d) :
    ContDiffOn ℝ ∞ (actualEndPullback G E nu ell B hB omega side s)
      (offAxisSeamDomain G E nu ell B hB side s) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := actualBoundaryNormalChart G E nu ell B hB s
  have hf : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ (uniformizingMap G nu C)
      (offAxisSeamDomain G E nu ell B hB side s) := by
    intro z hz
    exact (uniformizingMap_contMDiffAt G nu C hz.1.1 hz.1.2).contMDiffWithinAt
  have hp := manifoldPullback_contMDiffOn 𝓘(ℝ, Model 4) (𝓡 4)
    (actualAmbientEndMatrix G E nu ell B hB omega side) (uniformizingMap G nu C)
    (offAxisSeamDomain_isOpen G E nu ell B hB side s) hf
    (t := originalSeamOpen G side) (fun _ hz => hz.2)
    (actualAmbientEndMatrix_smooth G E nu ell B hB hnu omega hcompat side)
  apply contDiffOn_clm_apply.mpr
  intro v
  have hv : ContMDiff 𝓘(ℝ, Model 4) (𝓘(ℝ, Model 4)).tangent ∞
      (fun z : Model 4 =>
        (⟨z, (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v⟩ :
          TangentBundle 𝓘(ℝ, Model 4) (Model 4))) := by
    apply contMDiff_vectorSpace_iff_contDiff.mpr
    change ContDiff ℝ ∞ (fun _ : Model 4 => v)
    exact contDiff_const
  exact (hp.comp hv.contMDiffOn (fun _ hz => hz)).contDiffOn

private theorem actualEndWeight_offAxis_smooth (side : Bool) (s : Surface d) (z : Model 4)
    (hz : z ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s))
    (hn : normalProjection z ≠ 0)
    (hseam : uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z ∈
      originalSeamOpen G side) :
    ContDiffAt ℝ ∞ (actualBoundaryCoverEndWeight G E nu ell B hB side s) z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := actualBoundaryNormalChart G E nu ell B hB s
  have hq := uniformizingMap_contMDiffAt G nu C hz hn
  have hchi : ContMDiffAt 𝓘(ℝ, Model 4) 𝓘(ℝ, ℝ) ∞
      (fun w => actualEndCorrectionCutoff G E side (uniformizingMap G nu C w)) z :=
    (actualEndCorrectionCutoff_properties G E side).1.contMDiffAt.comp z hq
  have ht := ((actualSeamRealTime_smooth G side _ hseam).contMDiffAt
    ((originalSeamOpen G side).isOpen.mem_nhds hseam)).comp z hq
  have htau : ContMDiffAt 𝓘(ℝ, Model 4) 𝓘(ℝ, ℝ) ∞
      (fun w => actualEndCorrectionTimeCutoff (actualSeamRealTime G side
        (uniformizingMap G nu C w))) z :=
    actualEndCorrectionTimeCutoff_smooth.contMDiff.contMDiffAt.comp z ht
  exact (hchi.mul htau).contDiffAt

private theorem offAxisEndMatrix_smoothAt (hnu : nu ≠ 0)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) (side : Bool) (s : Surface d) (z : Model 4)
    (hz : z ∈ offAxisSeamDomain G E nu ell B hB side s) :
    ContDiffAt ℝ ∞ (actualBoundaryCoverOffAxisEndMatrix G E nu ell B hB omega side s) z := by
  letI := G.ambientCharts
  have hm := (actualEndPullback_contDiffOn G E nu ell B hB omega hnu hcompat side s z hz).contDiffAt
    ((offAxisSeamDomain_isOpen G E nu ell B hB side s).mem_nhds hz)
  have hg : ContDiffAt ℝ ∞
      (fun w : Model 4 => (killingGauge ell (normalProjection w) : Matrix2)) z :=
    (killingGauge_contDiffAt ell hz.1.2).comp z normalProjection.contDiff.contDiffAt
  have hi := su2Inverse_contDiffAt (fun w : Model 4 => killingGauge ell (normalProjection w)) hg
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro v
  have hv := hm.clm_apply (contDiffAt_const (c := v))
  have hmul := matrix_contDiffAt_mul_coordinates
    (matrix_contDiffAt_mul_coordinates hg hv) hi
  have he : (fun x : Model 4 =>
      actualBoundaryCoverOffAxisEndMatrix G E nu ell B hB omega side s x v) =
      (fun x : Model 4 => (killingGauge ell (normalProjection x) : Matrix2) *
        actualEndPullback G E nu ell B hB omega side s x v *
        (((killingGauge ell (normalProjection x))⁻¹ : SU2) : Matrix2)) := by
    funext x
    rfl
  rw [he]
  exact hmul.contDiffWithinAt

/-- The ACTUAL original end correction has a smooth matrix coefficient on
every complete uniformizing source. All original cutoffs, every B-chart, both
ends, every time and every tangent direction remain in this construction. -/
theorem actualBoundaryCoverEndMatrix_contDiffOn (hnu : nu ≠ 0)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) (side : Bool) (s : Surface d) :
    ContDiffOn ℝ ∞ (actualBoundaryCoverEndMatrix G E nu ell B hB omega side s)
      (uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  intro z hz
  by_cases hn : normalProjection z = 0
  · exact (actualBoundaryCoverEndMatrix_axis_smooth G E nu ell B hB omega side s z hz hn).contDiffWithinAt
  · by_cases hchi : uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z ∈
        tsupport (actualEndCorrectionCutoff G E side)
    · have hseam : uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z ∈
          originalSeamOpen G side :=
        ((actualEndCorrectionCutoff_properties G E side).2.2.2 hchi).1
      have hw := actualEndWeight_offAxis_smooth G E nu ell B hB side s z hz hn hseam
      have hm := offAxisEndMatrix_smoothAt G E nu ell B hB omega hnu hcompat side s z
        ⟨⟨hz, hn⟩, hseam⟩
      have he : actualBoundaryCoverEndMatrix G E nu ell B hB omega side s =ᶠ[𝓝 z]
          (fun w : Model 4 => actualBoundaryCoverEndWeight G E nu ell B hB side s w •
            actualBoundaryCoverOffAxisEndMatrix G E nu ell B hB omega side s w) := by
        filter_upwards [(isOpen_ne_fun normalProjection.continuous continuous_const).mem_nhds hn]
          with w hw
        simp only [actualBoundaryCoverEndMatrix, if_neg hw]
      exact ((hw.smul hm).congr_of_eventuallyEq he).contDiffWithinAt
    · have hw := actualBoundaryCoverEndWeight_zero_outside_tsupport G E nu ell B hB side s z hz hchi
      exact (contDiffAt_const.congr_of_eventuallyEq
        (patch_zero_of_weight_germ G E nu ell B hB omega side s z hw)).contDiffWithinAt

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverEndExtension
end
end

/- BEGIN EXACT BODY 6: KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverBaseConnection -/
section

/-!
The actual base connection term in the original B-dependent angular form is
retained.  The original radius-preserving uniformizer fixes the base and its
base differential, so this term has its literal smooth extension across the
axis.  Together with the already verified normal remainder this gives the
full angular contribution, with its original sign and physical cutoff.
This is not the full reference connection: the actual Abar/end summand and
the native localLift comparison remain separate obligations.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Family KnotHolonomy.Family.SU2Characters
open NormalCone CompatibleCover SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions ASDSectors
open KnotHolonomy.ContractRevision20261025.NativeNormalCutoffCovariance
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryLiftCoordinates NativeActualBoundaryRelativeReduction
open NativeActualBoundaryTransitionGeometry NativeActualRelativeAdaptedNormalCharts
open NativeActualPreferredBaseRestrictedNormalCharts NativeActualBoundaryAngularEnd
open NativeActualFinalConeMetricData
open NativeActualBoundarySmoothEndMatrix NativeActualPreferredConeOverlap
open KnotHolonomy.ContractRevision20261027
open NativeActualBoundaryCoverNormalResidual NativeActualCoverUniformizerCalculus
open NativeActualBoundaryCoverGaugeNormal

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverBaseConnection

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

private def baseProjectionCLM : Model 4 →L[ℝ] Model 2 :=
  (ContinuousLinearMap.fst ℝ (Model 2) (Model 2)).comp
    originalFourCoordinateSplit.toContinuousLinearMap

private theorem baseProjectionCLM_apply (z : Model 4) :
    baseProjectionCLM z = baseCoordinates z := by
  change (originalFourCoordinateSplit z).1 = baseCoordinates z
  exact (actualBaseCoordinates_eq_originalSplit z).symm

/-- The literal -omega*chi_B*alpha base term, using the actual corrected normal
connection, original H and original physical normal radius. -/
def actualCoveredBaseConnectionMatrix (omega : ℝ) (s : Surface d) (z : Model 4) :
    Model 4 →L[ℝ] Matrix2 :=
  (-omega * actualBoundaryAngularCutoff G E nu ell B hB ‖normalProjection z‖) •
    (((ContinuousLinearMap.id ℝ ℝ).smulRight H).comp
      ((actualRelativeConnectionWholeModel G s (baseCoordinates z)).comp baseProjectionCLM))

theorem actualCoveredBaseConnectionMatrix_apply (omega : ℝ) (s : Surface d)
    (z v : Model 4) :
    actualCoveredBaseConnectionMatrix G E nu ell B hB omega s z v =
      (-omega * actualBoundaryAngularCutoff G E nu ell B hB ‖normalProjection z‖ *
        actualRelativeConnectionWholeModel G s (baseCoordinates z) (baseCoordinates v)) • H := by
  change (-omega * actualBoundaryAngularCutoff G E nu ell B hB ‖normalProjection z‖) •
    (actualRelativeConnectionWholeModel G s (baseCoordinates z) (baseProjectionCLM v) • H) = _
  rw [baseProjectionCLM_apply, smul_smul]

theorem actualCoveredBaseConnectionMatrix_smooth (omega : ℝ) (s : Surface d) :
    ContDiff ℝ ∞ (actualCoveredBaseConnectionMatrix G E nu ell B hB omega s) := by
  have hα : ContDiff ℝ ∞ (fun z : Model 4 =>
      actualRelativeConnectionWholeModel G s (baseCoordinates z)) := by
    have he : (fun z : Model 4 => actualRelativeConnectionWholeModel G s (baseCoordinates z)) =
        actualRelativeConnectionWholeModel G s ∘ baseProjectionCLM := by
      funext z
      rw [Function.comp_apply, baseProjectionCLM_apply]
    rw [he]
    exact (actualRelativeConnectionWholeModel_contDiff G s).comp baseProjectionCLM.contDiff
  have hχ : ContDiff ℝ ∞ (fun z : Model 4 =>
      -omega * actualBoundaryAngularCutoff G E nu ell B hB ‖normalProjection z‖) :=
    contDiff_const.mul ((actualBoundaryAngularCutoff_norm_smooth G E nu ell B hB).comp
      normalProjection.contDiff)
  have hH : ContDiff ℝ ∞ (fun _ : Model 4 =>
      (ContinuousLinearMap.id ℝ ℝ).smulRight H) := contDiff_const
  exact hχ.smul (hH.clm_comp (hα.clm_comp contDiff_const))

/-- Actual differential pullback, for every original off-axis point and tangent.
No new base coefficient or pullback identity is assumed. -/
theorem actualCoveredBaseConnectionMatrix_pullback (omega : ℝ) (s : Surface d)
    (z v : Model 4) (hz : normalProjection z ≠ 0) :
    (-omega * actualBoundaryAngularCutoff G E nu ell B hB
        (normalRadius (normalUniformizingCoordinates nu z)) *
      actualRelativeConnectionWholeModel G s
        (baseCoordinates (normalUniformizingCoordinates nu z))
        (baseCoordinates (fderiv ℝ (normalUniformizingCoordinates nu) z v))) • H =
      actualCoveredBaseConnectionMatrix G E nu ell B hB omega s z v := by
  rw [actualOriginalCoverRadialCutoff, actualUniformizingCoordinates_base,
    actualOriginalCoverFDerivBase nu z v hz, actualCoveredBaseConnectionMatrix_apply]

theorem actualCoveredBaseConnectionMatrix_conjugates (omega : ℝ) (s : Surface d)
    (z v : Model 4) :
    (killingGauge ell (normalProjection z) : Matrix2) *
        actualCoveredBaseConnectionMatrix G E nu ell B hB omega s z v *
        (((killingGauge ell (normalProjection z))⁻¹ : SU2) : Matrix2) =
      actualCoveredBaseConnectionMatrix G E nu ell B hB omega s z v := by
  rw [actualCoveredBaseConnectionMatrix_apply, Matrix.mul_smul, Matrix.smul_mul,
    killingGauge_conjugates_H]

/-- Both terms of the same actual angular form, pulled back by the original
uniformizer. The base normal connection term is not discarded. -/
def actualCoveredFullAngularMatrixForm (omega : ℝ) (s : Surface d) :
    TangentMatrixForm 𝓘(ℝ, Model 4) (M := Model 4) := fun z =>
  actualCoveredCutoffNormalMatrixForm G E nu ell B hB omega z +
    (actualCoveredBaseConnectionMatrix G E nu ell B hB omega s z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap

theorem actualCoveredFullAngularMatrixForm_finalChart (omega : ℝ) (s : Surface d)
    (z v : Model 4) (hz : normalProjection z ≠ 0)
    (hchart : normalUniformizingCoordinates nu z ∈ (actualFinalNormalChart G s).chart.source)
    (hn : ¬ ((normalUniformizingCoordinates nu z) 2 = 0 ∧
      (normalUniformizingCoordinates nu z) 3 = 0)) :
    actualCoveredFullAngularMatrixForm G E nu ell B hB omega s z v =
      (-omega * actualBoundaryCutoffAngularForm G E nu ell B hB
        (normalChartPoint G (actualFinalNormalChart G s)
          (normalUniformizingCoordinates nu z) hchart hn)
        (normalChartVector G (actualFinalNormalChart G s)
          (normalUniformizingCoordinates nu z) hchart hn
          (fderiv ℝ (normalUniformizingCoordinates nu) z v))) • H := by
  change actualCoveredCutoffNormalMatrixForm G E nu ell B hB omega z v +
    actualCoveredBaseConnectionMatrix G E nu ell B hB omega s z v = _
  rw [actualCoveredCutoffNormalMatrixForm_apply G E nu ell B hB omega z v hz,
    actualCoveredBaseConnectionMatrix_apply,
    actualBoundaryCutoffAngularForm_finalChart G E nu ell B hB,
    actualOriginalCoverRadialCutoff,
    actualOriginalCoverAngularCoefficient nu z v hz,
    actualUniformizingCoordinates_base, actualOriginalCoverFDerivBase nu z v hz,
    angularCoefficient_eq_normalAngular, originalNormalAngular_eq_nativeTheta _ _ hz,
    ← add_smul]
  congr 1
  ring

def actualKilledAngularConnectionExtension (omega : ℝ) (s : Surface d) (z : Model 4) :
    Model 4 →L[ℝ] Matrix2 :=
  actualKilledNormalMatrixExtension G E nu ell B hB omega z +
    actualCoveredBaseConnectionMatrix G E nu ell B hB omega s z

theorem actualKilledAngularConnectionExtension_smooth (omega : ℝ) (s : Surface d)
    (hintegral : (nu : ℝ) * omega = ell) :
    ContDiff ℝ ∞ (actualKilledAngularConnectionExtension G E nu ell B hB omega s) :=
  (actualKilledNormalMatrixExtension_smooth G E nu ell B hB omega hintegral).add
    (actualCoveredBaseConnectionMatrix_smooth G E nu ell B hB omega s)

/-- The actual full SU2 gauge transform equals the smooth full angular
extension at every original off-axis point and every tangent. -/
theorem actualKilledFullAngularMatrixForm_eq_extension (omega : ℝ) (s : Surface d)
    (z v : Model 4) (hz : normalProjection z ≠ 0) :
    manifoldGaugeTransform 𝓘(ℝ, Model 4)
      (actualCoveredFullAngularMatrixForm G E nu ell B hB omega s)
      (fun y => killingGauge ell (normalProjection y)) z v =
        actualKilledAngularConnectionExtension G E nu ell B hB omega s z v := by
  have hnormal := actualKilledCutoffNormalMatrixForm_eq_extension G E nu ell B hB omega z v hz
  rw [manifoldGaugeTransform_apply] at hnormal ⊢
  change (killingGauge ell (normalProjection z) : Matrix2) *
      (actualCoveredCutoffNormalMatrixForm G E nu ell B hB omega z v +
        actualCoveredBaseConnectionMatrix G E nu ell B hB omega s z v) *
      (((killingGauge ell (normalProjection z))⁻¹ : SU2) : Matrix2) - _ =
    actualKilledNormalMatrixExtension G E nu ell B hB omega z v +
      actualCoveredBaseConnectionMatrix G E nu ell B hB omega s z v
  rw [Matrix.mul_add, Matrix.add_mul,
    actualCoveredBaseConnectionMatrix_conjugates G E nu ell B hB omega s z v,
    ← hnormal]
  abel

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverBaseConnection
end
end

/- BEGIN EXACT BODY 7: KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverAngularAtlas -/
section

/-!
The actual full angular coefficient is now compared on every original
B-dependent restricted chart and its entire original OffAxisSource.  The
chart differential is the actual mfderiv of the original radius-preserving
uniformizer.  Both the normal theta term and the actual base connection alpha
are retained.  This supplies the angular summand only; the same Abar/end
summand and the complete native CoverConnectionCondition remain separate.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Family KnotHolonomy.Family.SU2Characters
open NormalCone CompatibleCover SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261025.NativeNormalCutoffCovariance
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryLiftCoordinates NativeActualBoundaryRelativeReduction
open NativeActualBoundaryTransitionGeometry NativeActualRelativeAdaptedNormalCharts
open NativeActualPreferredBaseRestrictedNormalCharts NativeActualBoundaryAngularEnd
open NativeActualFinalConeMetricData NativeActualBoundaryNormalCharts NativeActualBoundaryKillingFrame
open NativeActualBoundarySmoothEndMatrix NativeActualPreferredConeOverlap
open KnotHolonomy.ContractRevision20261027
open NativeActualBoundaryCoverNormalResidual NativeActualCoverUniformizerCalculus
open NativeActualBoundaryCoverGaugeNormal NativeActualBoundaryCoverBaseConnection

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverAngularAtlas

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Completion.Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- The same actual eta_B, including the base normal connection, on every
point of every B-dependent restricted chart and every original tangent. -/
theorem actualBoundaryCutoffAngularForm_boundaryChart (s : Surface d)
    (z : Model 4)
    (hz : z ∈ (actualBoundaryNormalChart G E nu ell B hB s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (v : Model 4) :
    actualBoundaryCutoffAngularForm G E nu ell B hB
      (normalChartPoint G (actualBoundaryNormalChart G E nu ell B hB s) z hz hn)
      (normalChartVector G (actualBoundaryNormalChart G E nu ell B hB s) z hz hn v) =
      actualBoundaryAngularCutoff G E nu ell B hB (normalRadius z) *
        (angularCoefficient z v +
          actualRelativeConnectionWholeModel G s (baseCoordinates z) (baseCoordinates v)) := by
  have hzold := ((actualBoundaryNormalChart_source G E nu ell B hB s z).mp hz).1
  exact actualBoundaryCutoffAngularForm_finalChart G E nu ell B hB s z hzold hn v

theorem actualCoveredFullAngularMatrixForm_boundaryChart (omega : ℝ) (s : Surface d)
    (z v : Model 4) (hz : normalProjection z ≠ 0)
    (hchart : normalUniformizingCoordinates nu z ∈
      (actualBoundaryNormalChart G E nu ell B hB s).chart.source)
    (hn : ¬ ((normalUniformizingCoordinates nu z) 2 = 0 ∧
      (normalUniformizingCoordinates nu z) 3 = 0)) :
    actualCoveredFullAngularMatrixForm G E nu ell B hB omega s z v =
      (-omega * actualBoundaryCutoffAngularForm G E nu ell B hB
        (normalChartPoint G (actualBoundaryNormalChart G E nu ell B hB s)
          (normalUniformizingCoordinates nu z) hchart hn)
        (normalChartVector G (actualBoundaryNormalChart G E nu ell B hB s)
          (normalUniformizingCoordinates nu z) hchart hn
          (fderiv ℝ (normalUniformizingCoordinates nu) z v))) • H := by
  have hold := ((actualBoundaryNormalChart_source G E nu ell B hB s
    (normalUniformizingCoordinates nu z)).mp hchart).1
  exact actualCoveredFullAngularMatrixForm_finalChart G E nu ell B hB omega s z v hz hold hn

/-- The genuine original coverTangent is exactly the chart vector of the
actual Euclidean derivative, on the entire original OffAxisSource. -/
theorem actualBoundaryCoverTangent_chartVector (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (z : OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB s))
      (v : Model 4)
      (hn : ¬ ((normalUniformizingCoordinates nu z.val) 2 = 0 ∧
        (normalUniformizingCoordinates nu z.val) 3 = 0)),
      coverTangent nu (actualBoundaryNormalChart G E nu ell B hB s) z v =
        normalChartVector G (actualBoundaryNormalChart G E nu ell B hB s)
          (normalUniformizingCoordinates nu z.val) z.property.1 hn
          (fderiv ℝ (normalUniformizingCoordinates nu) z.val v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro z v hn
  let C := actualBoundaryNormalChart G E nu ell B hB s
  have hz : normalProjection z.val ≠ 0 := actualOffAxisSource_normal_ne_zero G nu C z
  have hc : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) C.chart
      (normalUniformizingCoordinates nu z.val) :=
    (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds z.property.1)).mdifferentiableAt (by simp)
  have hu : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4)
      (normalUniformizingCoordinates nu) z.val :=
    (normalUniformizingCoordinates_contDiffAt nu hz).contMDiffAt.mdifferentiableAt (by simp)
  have hd := mfderiv_comp_apply z.val hc hu
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
  rw [mfderiv_eq_fderiv] at hd
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at hd
  change inclusionDerivativeInverse G (coverPoint nu C z)
    (uniformizingDerivative G nu C z.val
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) =
    inclusionDerivativeInverse G (coverPoint nu C z)
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart (normalUniformizingCoordinates nu z.val)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (normalUniformizingCoordinates nu z.val)).symm
          (fderiv ℝ (normalUniformizingCoordinates nu) z.val v)))
  exact congrArg (inclusionDerivativeInverse G (coverPoint nu C z)) hd

/-- Full actual angular coefficient at every original coverPoint and original
coverTangent. No local section, new puncture, radius or cut ray is assumed. -/
theorem actualCoveredFullAngularMatrixForm_coverPoint (omega : ℝ) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (z : OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB s))
      (v : Model 4),
      actualCoveredFullAngularMatrixForm G E nu ell B hB omega s z.val v =
        (-omega * actualBoundaryCutoffAngularForm G E nu ell B hB
          (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)
          (coverTangent nu (actualBoundaryNormalChart G E nu ell B hB s) z v)) • H := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro z v
  let C := actualBoundaryNormalChart G E nu ell B hB s
  have hz := actualOffAxisSource_normal_ne_zero G nu C z
  have hn : ¬ ((normalUniformizingCoordinates nu z.val) 2 = 0 ∧
      (normalUniformizingCoordinates nu z.val) 3 = 0) := by
    intro h
    exact z.property.2 ((C.surface_iff _ z.property.1).mpr h)
  have h := actualCoveredFullAngularMatrixForm_boundaryChart G E nu ell B hB
    omega s z.val v hz z.property.1 hn
  rw [actualBoundaryCoverTangent_chartVector G E nu ell B hB s z v hn]
  exact h

/-- The same smooth full-axis angular extension lies in the original su2,
including the actual nonzero base connection contribution on the axis. -/
theorem actualKilledAngularConnectionExtension_su2 (omega : ℝ) (s : Surface d)
    (z v : Model 4) :
    actualKilledAngularConnectionExtension G E nu ell B hB omega s z v ∈ su2 := by
  change actualKilledNormalMatrixExtension G E nu ell B hB omega z v +
    actualCoveredBaseConnectionMatrix G E nu ell B hB omega s z v ∈ su2
  rw [actualKilledNormalMatrixExtension_apply, actualCoveredBaseConnectionMatrix_apply]
  exact su2.add_mem (su2.smul_mem _ H_mem_su2) (su2.smul_mem _ H_mem_su2)

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverAngularAtlas
end
end

/- BEGIN EXACT BODY 8: KnotHolonomy.ContractRevision20261027.NativeActualJointRaw -/
section

/-!
One literal original Raw value on the same completed immersed disk, same E,
same full B-dependent atlas, same fixed End/Adjoint geometries, and same actual
prescribed C. Its two native derivatives are the actual D0 + ad(C-A0) values.
The physical ambientReference is the already constructed nonsingular Abar;
it is not a characteristic-number bulkReference or a separately chosen B0.

The order, weight and delta remain the original parameters. This Raw definition
is available for every order, hence for every original m >= 4. The inequality
4 <= order remains required by the separate GeometryConditions output. No
geometry-completion, cover coefficient, analytic admission, Fredholm, gauge,
spectral-weight or characteristic-number output is accepted as an assumption.

The original nonlinear configuration/equation/gauge admission uses phi = 1.
Only the original deformation and its target spaces use Raw.weight; this
definition does not identify those domains or change their derivative orders.
In particular the original (degree, order) pairs (1,m-1), (2,m-2), (1,m),
(0,m-1), (2,m-1) remain in Raw.OriginalDomainGaugeAdmissionOutput.

UNEXECUTED. The actual native2 SOURCE receipt is separate from this new value's
SOURCE check. Before this module is checked, the native2 dependency chain must
be migrated to the single exact fixed-geometry74 owner and the actual qualified
AtlasModel provider. Old SOURCE owners and their new qualified owners must not
be imported together. Full coverConnection and joint GeometryConditions,
weighted analytic transport, Thom--Euler, full03.06 and 6--10 remain open.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryNormalCharts NativeActualBoundaryOrbifoldAtlas
open NativeActualMetricVolumeMeasure NativeActualBoundaryRelativeReduction
open NativeActualBoundaryEndConnection NativeActualBoundaryNormalReference
open KnotHolonomy.ContractRevision20261027
open NativeActualEndAdjointGeometry NativeActualReferenceInducedConnections


namespace KnotHolonomy.ContractRevision20261027.NativeActualJointRaw

universe u
variable {K : Representative} {d : ImmersedDisk K}

/-- The original raw carrier with all fields filled by the same actual objects.
No completed geometric or analytic output appears among its inputs. -/
def actualBoundaryRaw (G : Completion.Geometry d) (E : FramedSU2Bundle.{u} d G)
    (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
    (hB : ASDReference.BoundaryNormalForm nu ell B) (hnu : 0 < nu)
    (omega : ℝ) (hcompat : (nu : ℝ) * omega = (ell : ℝ))
    (order : ℕ) (weight : Complement G → ℝ) (delta : Bool → ℝ) :
    ASDSetup.Raw.{u} d nu omega := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  let hnu0 : nu ≠ 0 := Nat.ne_of_gt hnu
  exact {
    completion := G
    bundle := E
    adjoint := actualAdjointGeometry G E
    endGeometry := actualEndGeometry G E
    atlas := actualBoundaryOrbifoldAtlas G E nu ell B hB hnu omega hcompat
    metricData := actualBoundaryMetricData G E nu ell B hB hnu
    measure := actualMetricVolume G (actualBoundaryMetricData G E nu ell B hB hnu).metric
    reference := actualBoundarySU2Reference G E nu ell B hB hnu0 omega hcompat
    nativeAdjoint := actualNativeAdjointConnection G E nu ell B hB hnu0 omega hcompat
    nativeEnd := actualNativeEndConnection G E nu ell B hB hnu0 omega hcompat
    order := order
    weight := weight
    delta := delta
    normalReduction := actualBoundaryNormalReduction G E nu ell B hB
    cutoff := actualBoundaryAngularCutoff G E nu ell B hB
    angularForm := actualBoundaryCutoffAngularForm G E nu ell B hB
    ambientReference := actualBoundaryEndConnection G E nu ell B hB omega
    boundary := B
  }

end KnotHolonomy.ContractRevision20261027.NativeActualJointRaw
end
end

/- BEGIN EXACT BODY 9: KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverConnection -/
section

/-!
The SAME actual native reference connection now has its literal full-cover
coefficient on every original B-dependent chart. Both original weighted end
summands and the full angular term are retained. The actual full-axis end
extension and the actual angular extension provide smoothness, and their
pointwise sum agrees with the already constructed native pullback law.

The final coefficient acts on the unchanged physical AdjointModel. Its
comparison with HilbertSU2 uses the already proved normalized half-trace
isometry. A finite-dimensional linear retraction is used only to present the
actual su(2)-valued smooth family; it returns each actual matrix unchanged.
No norm, topology, radius, section space, tangent, cutoff, or sign is replaced.
No cover-connection, geometry-completion, or analytic output is assumed.

SOURCE execution, all-owned/axiom/same-source qualification, external native
restore, and formal adoption remain separate. Full GeometryConditions and
weighted analytic admission are not claimed by this source alone.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology Manifold ContDiff Bundle BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.SU2Characters
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261025
open NativeOriginalSeamMetric NativeNormalMeridianTangent
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryRelativeReduction NativeActualBoundaryNormalReference
open NativeActualBoundaryNormalCharts NativeActualBoundaryOffAxisFrame
open NativeActualBoundaryKillingFrame NativeActualBoundaryAdjointFrame
open NativeActualBoundaryFrameRegularity
open NativeActualBoundaryOrbifoldAtlas NativeActualBoundaryOrbifoldCharts
open NativeActualAdjointModelIdentification NativeActualBoundaryAmbientEndMatrix
open NativeActualEndCorrectionCutoff
open KnotHolonomy.ContractRevision20261027
open NativeActualEndAdjointGeometry NativeActualReferenceInducedConnections
open NativeActualBoundaryReferenceMatrix NativeActualBoundaryLocalLiftCoordinates
open NativeActualBoundaryCoverTangent NativeActualBoundaryNativeCoverLaw
open NativeActualBoundaryCoverEndWeightGerm NativeActualBoundaryCoverEndExtension
open NativeActualBoundaryCoverBaseConnection NativeActualBoundaryCoverAngularAtlas
open CompatibleCover SU2HilbertTrace


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverConnection

attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
local notation "I4" => 𝓘(ℝ, Model 4)
local notation "Adj" => ASDAdjoint.AdjointModel

/-- The retraction only detects the smooth original su(2) range. -/
private def matrixSU2Retraction : Matrix2 →L[ℝ] su2 :=
  SU2Coordinates.inclusion.toLinearMap.leftInverse.toContinuousLinearMap

private theorem matrixSU2Retraction_inclusion (A : su2) :
    matrixSU2Retraction (A : Matrix2) = A :=
  LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr SU2Coordinates.inclusion_injective) A

/-- The original bounded Hilbert adjoint action is a real-linear family. -/
private def hilbertAdjointLinear : su2 →ₗ[ℝ] (HilbertSU2 →L[ℝ] HilbertSU2) where
  toFun := adjoint
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro p
    change toActual.symm ⁅A + B, toActual p⁆ =
      toActual.symm ⁅A, toActual p⁆ + toActual.symm ⁅B, toActual p⁆
    rw [add_lie, map_add]
  map_smul' r A := by
    apply ContinuousLinearMap.ext
    intro p
    change toActual.symm ⁅r • A, toActual p⁆ = r • toActual.symm ⁅A, toActual p⁆
    rw [smul_lie, map_smul]

private def modelAdjointLinear : su2 →ₗ[ℝ] (Adj →L[ℝ] Adj) where
  toFun A := actualAdjointModelCoordinates.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((adjoint A).comp actualAdjointModelCoordinates.toContinuousLinearEquiv.toContinuousLinearMap)
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro p
    change actualAdjointModelCoordinates.symm (hilbertAdjointLinear (A + B)
        (actualAdjointModelCoordinates p)) = _
    rw [map_add, ContinuousLinearMap.add_apply, map_add]
    rfl
  map_smul' r A := by
    apply ContinuousLinearMap.ext
    intro p
    change actualAdjointModelCoordinates.symm (hilbertAdjointLinear (r • A)
        (actualAdjointModelCoordinates p)) = _
    rw [map_smul, ContinuousLinearMap.smul_apply, map_smul]
    rfl

private def modelAdjointCLM : su2 →L[ℝ] (Adj →L[ℝ] Adj) :=
  modelAdjointLinear.toContinuousLinearMap

private theorem modelAdjointCLM_hilbert (A : su2) (p : Adj) :
    actualAdjointModelCoordinates (modelAdjointCLM A p) =
      adjoint A (actualAdjointModelCoordinates p) :=
  actualAdjointModelCoordinates.apply_symm_apply _

/-- The original model tangent conversion, before substituting a concrete gauge. -/
private theorem euclidean_mvfderiv_apply (f : Model 4 → Matrix2) (z v : Model 4) :
    mvfderiv I4 f z v = fderiv ℝ f z v := by
  rw [mvfderiv_eq_fderiv]
  rfl

/-- Substitute literal matrix values without imposing a second form dictionary. -/
private theorem matrix_gauge_value_substitution
    {g gi dg X M Y : Matrix2}
    (hA : X = M) (hG : g * X * gi - dg * gi = Y) :
    g * M * gi - dg * gi = Y := by
  simpa only [hA] using hG

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Completion.Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- Both original weighted ends plus the full actual angular extension. -/
def actualBoundaryFullCoverMatrix (omega : ℝ) (s : Surface d) (z : Model 4) :
    Model 4 →L[ℝ] Matrix2 :=
  (∑ side : Bool, actualBoundaryCoverEndMatrix G E nu ell B hB omega side s z) +
    actualKilledAngularConnectionExtension G E nu ell B hB omega s z

/-- The entire actual coefficient has the original su(2) range, on and off axis. -/
theorem actualBoundaryFullCoverMatrix_su2 (omega : ℝ) (s : Surface d) (z v : Model 4) :
    actualBoundaryFullCoverMatrix G E nu ell B hB omega s z v ∈ su2 := by
  simp only [actualBoundaryFullCoverMatrix, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply]
  apply su2.add_mem
  · apply su2.sum_mem
    intro side _
    exact actualBoundaryCoverEndMatrix_su2 G E nu ell B hB omega side s z v
  · exact actualKilledAngularConnectionExtension_su2 G E nu ell B hB omega s z v

/-- Actual whole-source smoothness, including the complete original axis. -/
theorem actualBoundaryFullCoverMatrix_smooth (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) (s : Surface d) :
    ContDiffOn ℝ ∞ (actualBoundaryFullCoverMatrix G E nu ell B hB omega s)
      (uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s)) := by
  exact (ContDiffOn.sum (fun side _ =>
    actualBoundaryCoverEndMatrix_contDiffOn G E nu ell B hB omega hnu hcompat side s)).add
      (actualKilledAngularConnectionExtension_smooth G E nu ell B hB omega s hcompat).contDiffOn

/-- Thin actual inclusion identity, before substituting the large B-chart. -/
private theorem coordinatePullback_coverTangent_thin (n : ℕ) (C : AdaptedNormalChart G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (A : TangentMatrixForm (𝓡 4) (M := Ambient d))
      (z : OffAxisSource (G := G) n C) (v : Model 4),
      coordinatePullback (𝓡 4) A (uniformizingMap G n C) z.val v =
        A (coverPoint n C z).val
          (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d)
            (coverPoint n C z) (coverTangent n C z v)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro A z v
  let q := coverPoint n C z
  have hdi : mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q
      (coverTangent n C z v) =
      uniformizingDerivative G n C z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) := by
    change (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q)
      ((mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q).inverse
        (uniformizingDerivative G n C z.val
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v))) = _
    exact (inclusion_mfderiv_invertible G q).self_apply_inverse _
  rw [hdi]
  rfl

private theorem coverPoint_val_thin (n : ℕ) (C : AdaptedNormalChart G)
    (z : OffAxisSource (G := G) n C) :
    (coverPoint n C z).val = uniformizingMap G n C z.val := rfl

private theorem actualEndPullback_coverTangent (omega : ℝ) (side : Bool) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (z : actualBoundaryOffAxisDomain G E nu ell B hB s) (v : Model 4),
      coordinatePullback (𝓡 4) (actualAmbientEndMatrix G E nu ell B hB omega side)
        (uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s)) z.val v =
      actualAmbientEndMatrix G E nu ell B hB omega side
        (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z).val
        (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d)
          (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)
          (coverTangent nu (actualBoundaryNormalChart G E nu ell B hB s) z v)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro z v
  exact coordinatePullback_coverTangent_thin G nu (actualBoundaryNormalChart G E nu ell B hB s)
    (actualAmbientEndMatrix G E nu ell B hB omega side) z v

/-- Literal comparison with the SAME native reference coefficient on every
original OffAxis point and tangent. No equality premise is supplied by a caller. -/
theorem actualBoundaryFullCoverMatrix_nativeCoefficient (omega : ℝ) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (z : actualBoundaryOffAxisDomain G E nu ell B hB s) (v : Model 4),
      actualBoundaryFullCoverMatrix G E nu ell B hB omega s z.val v =
      actualBoundaryOffAxisKilledReference G E nu ell B hB omega s z
        (actualBoundaryOffAxisVector G E nu ell B hB s z v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro z v
  let C := actualBoundaryNormalChart G E nu ell B hB s
  let q := coverPoint nu C z
  let g : Matrix2 := killingGauge ell (normalProjection z.val)
  let gi : Matrix2 := ((killingGauge ell (normalProjection z.val))⁻¹ : KnotHolonomy.Family.SU2Characters.SU2)
  let dg := fderiv ℝ (fun y : Model 4 => (killingGauge ell (normalProjection y) : Matrix2)) z.val v
  let Aend : Bool → Matrix2 := fun side =>
    actualEndCorrectionCutoff G E side q.val •
      (actualEndCorrectionTimeCutoff (actualSeamRealTime G side q.val) •
        actualAmbientEndMatrix G E nu ell B hB omega side q.val
          (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q
            (coverTangent nu C z v)))
  let Aang : Matrix2 := (-omega * actualBoundaryCutoffAngularForm G E nu ell B hB
    (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)
    (coverTangent nu (actualBoundaryNormalChart G E nu ell B hB s) z v)) • H
  have hn := actualOffAxisSource_normal_ne_zero G nu C z
  have hend : (∑ side : Bool, actualBoundaryCoverEndMatrix G E nu ell B hB omega side s z.val v) =
      g * (∑ side : Bool, Aend side) * gi := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro side _
    rw [actualBoundaryCoverEndMatrix_offAxis G E nu ell B hB omega side s z.val v hn,
      actualEndPullback_coverTangent G E nu ell B hB omega side s z v]
    have hw : actualBoundaryCoverEndWeight G E nu ell B hB side s z.val =
        actualEndCorrectionCutoff G E side q.val *
          actualEndCorrectionTimeCutoff (actualSeamRealTime G side q.val) :=
      (congrArg (fun y : Ambient d => actualEndCorrectionCutoff G E side y *
        actualEndCorrectionTimeCutoff (actualSeamRealTime G side y))
          (coverPoint_val_thin G nu C z)).symm
    rw [hw]
    simp only [Aend, q, C, g, gi, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have hang : g * Aang * gi - dg * gi =
      actualKilledAngularConnectionExtension G E nu ell B hB omega s z.val v := by
    have h := actualKilledFullAngularMatrixForm_eq_extension G E nu ell B hB omega s z.val v hn
    have ha := actualCoveredFullAngularMatrixForm_coverPoint G E nu ell B hB omega s z v
    rw [manifoldGaugeTransform_apply, euclidean_mvfderiv_apply] at h
    simp only [ha] at h
    simpa only [g, gi, dg, Aang] using h
  have href := actualBoundaryOffAxisKilledReference_apply G E nu ell B hB omega s z v
  rw [actualBoundaryReferenceMatrix_apply] at href
  change actualBoundaryOffAxisKilledReference G E nu ell B hB omega s z
      (actualBoundaryOffAxisVector G E nu ell B hB s z v) =
    g * ((∑ side : Bool, Aend side) + Aang) * gi - dg * gi at href
  change (∑ side : Bool, actualBoundaryCoverEndMatrix G E nu ell B hB omega side s z.val v) +
      actualKilledAngularConnectionExtension G E nu ell B hB omega s z.val v = _
  rw [hend, ← hang, href, Matrix.mul_add, Matrix.add_mul]
  abel

/-- The same full-cover coefficient on the unchanged physical AdjointModel. -/
def actualBoundaryCoverCoefficient (omega : ℝ) (s : Surface d) (z : Model 4) :
    Model 4 →L[ℝ] Adj →L[ℝ] Adj :=
  modelAdjointCLM.comp
    (matrixSU2Retraction.comp (actualBoundaryFullCoverMatrix G E nu ell B hB omega s z))

/-- Literal normalized half-trace comparison of the actual coefficient action. -/
theorem actualBoundaryCoverCoefficient_hilbert (omega : ℝ) (s : Surface d)
    (z v : Model 4) (p : Adj) :
    actualAdjointModelCoordinates (actualBoundaryCoverCoefficient G E nu ell B hB omega s z v p) =
      adjoint (⟨actualBoundaryFullCoverMatrix G E nu ell B hB omega s z v,
        actualBoundaryFullCoverMatrix_su2 G E nu ell B hB omega s z v⟩ : su2)
        (actualAdjointModelCoordinates p) := by
  have hr := matrixSU2Retraction_inclusion
    (⟨actualBoundaryFullCoverMatrix G E nu ell B hB omega s z v,
      actualBoundaryFullCoverMatrix_su2 G E nu ell B hB omega s z v⟩ : su2)
  change actualAdjointModelCoordinates (modelAdjointCLM
    (matrixSU2Retraction (actualBoundaryFullCoverMatrix G E nu ell B hB omega s z v)) p) = _
  rw [modelAdjointCLM_hilbert, hr]

/-- All derivative orders and the entire original cover source are retained. -/
theorem actualBoundaryCoverCoefficient_smooth (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) (s : Surface d) :
    ContDiffOn ℝ ∞ (actualBoundaryCoverCoefficient G E nu ell B hB omega s)
      (uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s)) := by
  have hM := actualBoundaryFullCoverMatrix_smooth G E nu ell B hB hnu omega hcompat s
  exact contDiffOn_const.clm_comp (contDiffOn_const.clm_comp hM)

/-- Skewness is for the original physical half-trace inner product, not an
operator norm or a substituted coefficient-space norm. It holds on the axis too. -/
theorem actualBoundaryCoverCoefficient_skew (omega : ℝ) (s : Surface d)
    (z v : Model 4) (a b : Adj) :
    inner ℝ (actualBoundaryCoverCoefficient G E nu ell B hB omega s z v a) b +
      inner ℝ a (actualBoundaryCoverCoefficient G E nu ell B hB omega s z v b) = 0 := by
  rw [← actualAdjointModelCoordinates_inner, ← actualAdjointModelCoordinates_inner a,
    actualBoundaryCoverCoefficient_hilbert, actualBoundaryCoverCoefficient_hilbert,
    adjoint_inner_skew, neg_add_cancel]

/-- The original CoverConnectionCondition for the SAME actual C and its actual
native adjoint derivative, on every original chart and every global smooth T.
No geometric or analytic completion output is among the hypotheses. -/
theorem actualBoundaryCoverConnection (hnu : 0 < nu) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) (s : Surface d) :
    ∃ Kcover : Model 4 → Model 4 →L[ℝ] Adj →L[ℝ] Adj,
      ASDAdjoint.CoverConnectionCondition E
        ((actualBoundaryOrbifoldAtlas G E nu ell B hB hnu omega hcompat).charts s)
        (actualAdjointGeometry G E)
        (actualBoundarySU2Reference G E nu ell B hB (Nat.ne_of_gt hnu) omega hcompat).val.val
        (actualNativeAdjointConnection G E nu ell B hB (Nat.ne_of_gt hnu) omega hcompat) Kcover := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
    actualAdjointSmoothBundle G E
  refine ⟨actualBoundaryCoverCoefficient G E nu ell B hB omega s, ?_⟩
  change ContDiffOn ℝ ∞ (actualBoundaryCoverCoefficient G E nu ell B hB omega s)
      (uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s)) ∧ _
  refine ⟨actualBoundaryCoverCoefficient_smooth G E nu ell B hB (Nat.ne_of_gt hnu) omega hcompat s, ?_, ?_⟩
  · intro z _ v a b
    exact actualBoundaryCoverCoefficient_skew G E nu ell B hB omega s z v a b
  · intro T hT z v
    apply actualAdjointModelCoordinates.injective
    rw [map_add, actualBoundaryCoverCoefficient_hilbert]
    have h := actualBoundaryNativeCover_hilbert G E nu ell B hB hnu omega hcompat s T hT z v
    have hM := actualBoundaryFullCoverMatrix_nativeCoefficient G E nu ell B hB omega s z v
    have hA : (⟨actualBoundaryFullCoverMatrix G E nu ell B hB omega s z.val v,
        actualBoundaryFullCoverMatrix_su2 G E nu ell B hB omega s z.val v⟩ : su2) =
      ⟨actualBoundaryOffAxisKilledReference G E nu ell B hB omega s z
          (actualBoundaryOffAxisVector G E nu ell B hB s z v),
        actualBoundaryOffAxisKilledReference_su2 G E nu ell B hB omega s z _⟩ :=
      Subtype.ext hM
    rw [hA]
    exact h

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverConnection
end
end

/- BEGIN EXACT BODY 10: KnotHolonomy.ContractRevision20261027.NativeActualJointRawGeometry -/
section

/-!
The eleven original geometric output fields for one literal actual Raw value.
The first ten fields reuse their already constructed providers on exactly the
same values. The last field consumes the actual full-cover construction on
those values, rather than accepting CoverConnection or GeometryConditions as
a new premise. The source is pending that supplier's actual validation.

Every original order m >= 4 is retained. The original weight and delta are
unchanged values: this geometric theorem does not assert their analytic
admission, completion, maximality, gauge, spectral or Fredholm properties.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryNormalCharts NativeActualBoundaryOrbifoldAtlas
open NativeActualMetricVolumeMeasure NativeActualBoundaryRelativeReduction
open NativeActualBoundaryEndConnection NativeActualBoundaryNormalReference
open KnotHolonomy.ContractRevision20261027
open NativeActualEndAdjointGeometry NativeActualReferenceInducedConnections
open NativeActualJointRaw NativeActualBoundaryAtlasReduction
open NativeActualBoundaryCoverConnection

run_cmd do
  let env ← Lean.getEnv
  if env.contains
      `KnotHolonomy.ContractRevision20261027.NativeActualJointRawGeometry.actualBoundaryRaw_GeometryConditions then
    throwError "Actual same-Raw eleven geometric fields already have an owner"

namespace KnotHolonomy.ContractRevision20261027.NativeActualJointRawGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K}

/-- All eleven original conditions hold for the SAME actual B-dependent Raw,
with no final geometric or analytic output added to the input telescope. -/
theorem actualBoundaryRaw_GeometryConditions
    (G : Completion.Geometry d) (E : FramedSU2Bundle.{u} d G)
    (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
    (hB : ASDReference.BoundaryNormalForm nu ell B) (hnu : 0 < nu)
    (omega : ℝ) (hcompat : (nu : ℝ) * omega = (ell : ℝ))
    (order : ℕ) (horder : 4 ≤ order)
    (weight : Complement G → ℝ) (delta : Bool → ℝ) :
    (actualBoundaryRaw G E nu ell B hB hnu omega hcompat order weight delta).GeometryConditions := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact {
    order_admissible := horder
    metric := actualBoundaryMetricData_metricConditions G E nu ell B hB hnu
    volume := actualBoundaryMetricData_metricVolumeCondition G E nu ell B hB hnu
    ambient_smooth := actualBoundaryEndConnection_smooth G E nu ell B hB
      (Nat.ne_of_gt hnu) omega hcompat
    ambient_su2 := actualBoundaryEndConnection_su2 G E nu ell B hB omega
    parallelReduction := actualBoundaryEndConnection_parallel G E nu ell B hB omega
    angular := actualBoundaryMetricData_angularModelCondition G E nu ell B hB hnu
    normalReference := actualBoundaryNormalReferenceEquation G E nu ell B hB
      (Nat.ne_of_gt hnu) omega hcompat
    ends := actualBoundaryEndReference G E nu ell B hB (Nat.ne_of_gt hnu) omega hcompat
    atlasReduction := actualBoundaryAtlasReductionCondition G E nu ell B hB hnu omega hcompat
    coverConnection := fun s => actualBoundaryCoverConnection G E nu ell B hB hnu omega hcompat s
  }

end KnotHolonomy.ContractRevision20261027.NativeActualJointRawGeometry
end
end
