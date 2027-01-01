import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeEndFullChart
import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeEndMetricComparison

/-!
Differential identities for the literal four-dimensional native end chart.
These identify the original cone/end metric comparison with the genuine
native coordinate differential, retaining the original longitudinal speed.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Function Bundle Manifold Filter Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeEndMetricPullback
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open BoundaryNativeEndChart BoundaryNativeEndFullChart BoundaryNativeEndMetricComparison
open BoundaryConnectionRestriction

universe u
variable {K : Representative} {d : ImmersedDisk K}

theorem fullEndChart_mem_source (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) {p : fullEndSource}
    (hp : p ∈ (fullEndChartDiffeomorph G C side).source) :
    fullEndChartDiffeomorph G C side p ∈ C.chart.source :=
  C.chart.map_target hp.2

theorem fullEndChart_right_inverse (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) {p : fullEndSource}
    (hp : p ∈ (fullEndChartDiffeomorph G C side).source) :
    C.chart (fullEndChartDiffeomorph G C side p) = fullEndTubePoint (d := d) side p :=
  C.chart.right_inv hp.2

theorem fullEndChart_source_iff (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (p : fullEndSource) :
    p ∈ (fullEndChartDiffeomorph G C side).source ↔
      p.1 ∈ BoundaryFullCore.fullDomain (ASDGeometry.endKnot (K := K) side) ∧
        fullEndTubePoint (d := d) side p ∈ C.chart.target := by
  change (p ∈ (fullEndDiffeomorph G side).source ∧
    fullEndTubePoint (d := d) side p ∈ C.chart.target) ↔ _
  rw [fullEndDiffeomorph_mem_source]

def chartCoordinateDifferential (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (p : fullEndSource)
    (u : TangentSpace fullEndModel p) : Model 4 :=
  NormedSpace.fromTangentSpace (𝕜 := ℝ) (fullEndChartDiffeomorph G C side p)
    (mfderiv fullEndModel 𝓘(ℝ, Model 4) (fullEndChartDiffeomorph G C side) p u)

theorem chartCoordinateDifferential_toEnd (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) {p : fullEndSource}
    (hp : p ∈ (fullEndChartDiffeomorph G C side).source)
    (u : TangentSpace fullEndModel p) :
    chartToEndTangent G C side
      (tubeMap (ASDGeometry.endKnot (K := K) side) p.1, p.2)
      (fullEndChartDiffeomorph G C side p)
      (chartCoordinateDifferential G C side p u) =
      (mfderiv sourceModel (𝓡 3) (tubeMap (ASDGeometry.endKnot (K := K) side)) p.1 u.1,
        u.2) := by
  let ambientCharts := G.ambientCharts
  let F := fullEndChartDiffeomorph G C side
  let T := Prod.map (tubeMap (ASDGeometry.endKnot (K := K) side))
    (id : Completion.PositiveTime → Completion.PositiveTime)
  have hF := F.mdifferentiableAt (by simp) hp
  have hC := (C.smooth.contMDiffAt
    (C.chart.open_source.mem_nhds (fullEndChart_mem_source G C side hp))).mdifferentiableAt
      (by simp)
  have hT : MDifferentiableAt fullEndModel Completion.ambientEndModel T p :=
    ((tubeMap_contMDiff _).prodMap contMDiff_id).mdifferentiableAt (by simp)
  have hE := (openEndMap_isImmersion G side).contMDiff.mdifferentiableAt (by simp)
    (x := T p)
  have he : (C.chart ∘ F) =ᶠ[𝓝 p] fullEndTubePoint (d := d) side := by
    filter_upwards [F.open_source.mem_nhds hp] with q hq
    exact fullEndChart_right_inverse G C side hq
  have hc := mfderiv_comp p hC hF
  have hd := mfderiv_comp p hE hT
  have hm : mfderiv fullEndModel (𝓡 4) (C.chart ∘ F) p =
      mfderiv fullEndModel (𝓡 4) (fullEndTubePoint (d := d) side) p := he.mfderiv_eq
  rw [hc] at hm
  change _ = mfderiv fullEndModel (𝓡 4)
    (ASDGeometry.openEndMap (d := d) side ∘ T) p at hm
  rw [hd] at hm
  have hv := congrArg (fun L => L u) hm
  have ht : mfderiv fullEndModel Completion.ambientEndModel T p u =
      (mfderiv sourceModel (𝓡 3) (tubeMap (ASDGeometry.endKnot (K := K) side)) p.1 u.1,
        u.2) := by
    rw [mfderiv_prodMap ((tubeMap_contMDiff _).mdifferentiableAt (by simp))
      mdifferentiableAt_id, mfderiv_id]
    rfl
  apply (openEndDerivativeEquiv G side (T p)).injective
  change (openEndDerivativeEquiv G side (T p))
      ((openEndDerivativeEquiv G side (T p)).symm
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart (F p)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (F p)).symm
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F p)
              (mfderiv fullEndModel 𝓘(ℝ, Model 4) F p u))))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
  change _ = mfderiv Completion.ambientEndModel (𝓡 4)
    (ASDGeometry.openEndMap (d := d) side) (T p) _
  rw [← ht]
  exact hv

theorem nativeTubeParam_inverse_differential (Y : Representative)
    (x : nativeTubeSourceOpen Y) (u : TangentSpace sourceModel x) :
    mfderiv (𝓡 3) sourceModel (tubeInverse Y) (nativeTubeParam Y x)
      (mfderiv sourceModel (𝓡 3) (nativeTubeParam Y) x u) =
      nativeTubeSourceDerivativeEquiv Y x u := by
  have he : tubeInverse Y ∘ nativeTubeParam Y =
      (fun y : nativeTubeSourceOpen Y => (y : Source)) :=
    funext (tubeInverse_nativeTubeParam Y)
  have hc := mfderiv_comp x
    ((tubeInverse_contMDiffAt Y (nativeTubeParam_mem_puncturedTube Y x)).mdifferentiableAt
      (by simp))
    ((nativeTubeParam_contMDiff Y).mdifferentiableAt (by simp))
  rw [he] at hc
  exact (congrArg (fun L => L u) hc).symm

theorem patchedConeInner_nativeTubeParam (Y : Representative) (nu : ℝ)
    (x : nativeTubeSourceOpen Y) (hx : ‖x.val.2‖ ≤ innerRadius Y)
    (u v : TangentSpace sourceModel x) :
    patchedConeInner Y nu (nativeTubeParam Y x)
      (mfderiv sourceModel (𝓡 3) (nativeTubeParam Y) x u)
      (mfderiv sourceModel (𝓡 3) (nativeTubeParam Y) x v) =
      tubeProductConeTensor Y nu x.val
        (nativeTubeSourceDerivativeEquiv Y x u) (nativeTubeSourceDerivativeEquiv Y x v) := by
  rw [patchedConeInner_near Y nu (nativeTubeParam_mem_puncturedTube Y x)
    (by simpa only [tubeInverse_nativeTubeParam] using hx)]
  unfold nativeTubeConeInner
  rw [nativeTubeParam_inverse_differential, nativeTubeParam_inverse_differential,
    tubeInverse_nativeTubeParam]

theorem nativeTubeParam_inclusion_differential (Y : Representative)
    (x : nativeTubeSourceOpen Y) (u : TangentSpace sourceModel x.val) :
    mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement Y → UnitS3) (nativeTubeParam Y x)
      (mfderiv sourceModel (𝓡 3) (nativeTubeParam Y) x
        ((nativeTubeSourceDerivativeEquiv Y x).symm u)) =
      mfderiv sourceModel (𝓡 3) (tubeMap Y) x.val u := by
  have he : (Subtype.val : Complement Y → UnitS3) ∘ nativeTubeParam Y =
      tubeMap Y ∘ (Subtype.val : nativeTubeSourceOpen Y → Source) := rfl
  have hm := congrArg (fun f : nativeTubeSourceOpen Y → UnitS3 =>
    mfderiv sourceModel (𝓡 3) f x ((nativeTubeSourceDerivativeEquiv Y x).symm u)) he
  have hi : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : Complement Y → UnitS3)
      (nativeTubeParam Y x) := (inclusion Y).contMDiff.mdifferentiableAt (by simp)
  have hs : MDifferentiableAt sourceModel sourceModel
      (Subtype.val : nativeTubeSourceOpen Y → Source) x :=
    (show ContMDiff sourceModel sourceModel ∞
      (Subtype.val : nativeTubeSourceOpen Y → Source) from contMDiff_subtype_val).mdifferentiableAt
        (by simp)
  rw [mfderiv_comp x hi
    ((nativeTubeParam_contMDiff Y).mdifferentiableAt (by simp)),
    mfderiv_comp x ((tubeMap_contMDiff Y).mdifferentiableAt (by simp))
      hs] at hm
  change _ = mfderiv sourceModel (𝓡 3) (tubeMap Y) x.val
    (nativeTubeSourceDerivativeEquiv Y x ((nativeTubeSourceDerivativeEquiv Y x).symm u)) at hm
  rw [ContinuousLinearEquiv.apply_symm_apply] at hm
  exact hm

theorem endSpatialVector_nativeTube (G : Completion.Geometry d) (side : Bool)
    (t : Completion.PositiveTime)
    (x : nativeTubeSourceOpen (ASDGeometry.endKnot (K := K) side))
    (u : TangentSpace sourceModel x.val) (tau : ℝ) :
    ASDGeometry.endSpatialVector G side (endPosition side t (nativeTubeParam _ x))
      (endPosition_not_surface G side t (nativeTubeParam _ x))
      (mfderiv sourceModel (𝓡 3) (tubeMap (ASDGeometry.endKnot (K := K) side)) x.val u, tau) =
    mfderiv sourceModel (𝓡 3) (nativeTubeParam _) x
      ((nativeTubeSourceDerivativeEquiv _ x).symm u) := by
  let q := nativeTubeParam (ASDGeometry.endKnot (K := K) side) x
  have hi : (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : Complement (ASDGeometry.endKnot (K := K) side) → UnitS3) q).IsInvertible :=
    ⟨boundaryInclusionDerivativeEquiv side q, rfl⟩
  apply hi.inverse_apply_eq.mpr
  exact (nativeTubeParam_inclusion_differential _ x u).symm

/-- Exact local isometry equation between the given normal-chart cone tensor
and the actual native product-cone tensor. Both normal and time directions
are included, and the original knot speed is retained in tubeProductConeTensor. -/
theorem actual_full_native_metric_pullback (G : Completion.Geometry d)
    (D : ASDGeometry.MetricData G) {n : ℕ} (hD : ASDGeometry.MetricConditions G n D)
    (a : Completion.Surface d) (side : Bool) (t : Completion.PositiveTime)
    (ht : 1 < t.val)
    (x : nativeTubeSourceOpen (ASDGeometry.endKnot (K := K) side))
    (hr : ‖x.val.2‖ ≤ innerRadius (ASDGeometry.endKnot (K := K) side))
    (hxC : endTubePoint (d := d) side t x.val ∈ (D.normalCharts a).chart.target)
    (u v : TangentSpace fullEndModel (x.val, t)) :
    ASDGeometry.coneTensor n (D.surfaceMetrics a)
      (D.normalConnections a)
      (endChartCoordinates G (D.normalCharts a) side t x.val)
      (chartCoordinateDifferential G (D.normalCharts a) side (x.val, t) u)
      (chartCoordinateDifferential G (D.normalCharts a) side (x.val, t) v) =
      u.2 * v.2 + tubeProductConeTensor (ASDGeometry.endKnot (K := K) side) (n : ℝ)
        x.val u.1 v.1 := by
  let C := D.normalCharts a
  have hx : (x.val, t) ∈ (fullEndChartDiffeomorph G C side).source :=
    (fullEndChart_source_iff G C side (x.val, t)).2 ⟨x.property.1, hxC⟩
  let z := endChartCoordinates G C side t x.val
  let q := nativeTubeParam (ASDGeometry.endKnot (K := K) side) x
  have hz : z ∈ C.chart.source := endChartCoordinates_mem_source G C side t
    ⟨x.property.1, hxC⟩
  have hn : ¬ (z 2 = 0 ∧ z 3 = 0) := by
    intro h
    exact x.property.2 ((endChartCoordinates_axis_iff G C side t
      ⟨x.property.1, hxC⟩).1 h)
  have hb : C.chart z = ASDGeometry.openEndMap (d := d) side (endPosition side t q) :=
    endChartCoordinates_right_inverse G C side t ⟨x.property.1, hxC⟩
  let U := chartCoordinateDifferential G C side (x.val, t) u
  let V := chartCoordinateDifferential G C side (x.val, t) v
  have hc := hD.2.1.2.2 a z hz hn U V
  rw [chartVector_eq_endVector G C side (endPosition side t q)
      (endPosition_not_surface G side t q) z hz hn hb U,
    chartVector_eq_endVector G C side (endPosition side t q)
      (endPosition_not_surface G side t q) z hz hn hb V,
    chartPoint_eq_endPoint G C side (endPosition side t q)
      (endPosition_not_surface G side t q) z hz hn hb] at hc
  have h := hc.symm.trans (hD.2.2 side (endPosition side t q) ht
    (endPosition_not_surface G side t q) _ _)
  have hu := chartCoordinateDifferential_toEnd G C side hx u
  have hv := chartCoordinateDifferential_toEnd G C side hx v
  simp only [fullEndChartDiffeomorph_apply] at hu hv
  change chartToEndTangent G C side (endPosition side t q) z U = _ at hu
  change chartToEndTangent G C side (endPosition side t q) z V = _ at hv
  simp only [hu, hv, endBoundaryPoint_endPosition] at h
  change _ = u.2 * v.2 + patchedConeInner (ASDGeometry.endKnot (K := K) side) (n : ℝ) q
    (ASDGeometry.endSpatialVector G side (endPosition side t q)
      (endPosition_not_surface G side t q)
      (mfderiv sourceModel (𝓡 3) (tubeMap (ASDGeometry.endKnot (K := K) side)) x.val u.1, u.2))
    (ASDGeometry.endSpatialVector G side (endPosition side t q)
      (endPosition_not_surface G side t q)
      (mfderiv sourceModel (𝓡 3) (tubeMap (ASDGeometry.endKnot (K := K) side)) x.val v.1, v.2)) at h
  have hsu := endSpatialVector_nativeTube G side t x u.1 u.2
  have hsv := endSpatialVector_nativeTube G side t x v.1 v.2
  rw [hsu, hsv] at h
  have hm := patchedConeInner_nativeTubeParam (ASDGeometry.endKnot (K := K) side)
    (n : ℝ) x hr ((nativeTubeSourceDerivativeEquiv _ x).symm u.1)
      ((nativeTubeSourceDerivativeEquiv _ x).symm v.1)
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at hm
  exact h.trans (congrArg (fun r : ℝ => u.2 * v.2 + r) hm)

#print axioms chartCoordinateDifferential_toEnd
#print axioms patchedConeInner_nativeTubeParam
#print axioms actual_full_native_metric_pullback

end KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeEndMetricPullback
