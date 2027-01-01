import KnotHolonomy.ContractRevision20261109.SourceBoundaryCocycleTransport

/-!
Actual raw Seifert geometry in the SAME manuscript SOURCE complement.
The original Euclidean construction is first read in its literal reflected
sphere embedding, then the actual reflection is cancelled before applying
an identity-start ambient isotopy from the actual SOURCE knot to the chosen
SOURCE representative. No old WorkingDisk or old Raw is manufactured.
Only unsigned complement geometry is supplied here, never a signed index.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceRawComplementGeometry
open KnotHolonomy.Geometry KnotHolonomy.Family
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Handoff20261011.TargetSeifertPairing
open SourceEndpointContracts
attribute [local instance] positiveChartedSpace positive_isManifold

private theorem source_positive (x : TargetSpectralPoint) : 0 < x.m :=
  lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) x.hm

/-- The representative appearing in the original reflected Seifert construction. -/
abbrev rawMirrorRepresentative (m : ℕ) : Representative :=
  OrthogonalKnotTransport.transportRepresentative
    ActualMirrorSignedDisk12.reflection (OrientedDoubleTwistEmbedding.actualRepresentative m)

/-- The actual SOURCE class, without its reflection, is isotopic to d. -/
def actualSourceAmbient (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3 :=
  (Classical.choose ((mk_eq_mk_iff
    (OrientedDoubleTwistEmbedding.actualRepresentative x.m) d.representative).mp
      d.knot_eq.symm)).final

theorem actualSourceAmbient_range (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    actualSourceAmbient x d '' range (OrientedDoubleTwistEmbedding.actualRepresentative x.m) =
      range d.representative :=
  Classical.choose_spec ((mk_eq_mk_iff
    (OrientedDoubleTwistEmbedding.actualRepresentative x.m) d.representative).mp
      d.knot_eq.symm)

/-- The first map reverses the literal reflection already in the raw sphere map. -/
def actualSourceRawAmbient (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3 :=
  TwoTermRationalNumerator.spherePlaneMirror.symm.trans (actualSourceAmbient x d)

theorem rawMirrorRepresentative_point (m : ℕ) (z : Circle) :
    rawMirrorRepresentative m z = TwoTermRationalNumerator.spherePlaneMirror
      (OrientedDoubleTwistEmbedding.actualRepresentative m z) := rfl

theorem actualSourceRawAmbient_range (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    actualSourceRawAmbient x d '' range (rawMirrorRepresentative x.m) =
      range d.representative := by
  rw [←actualSourceAmbient_range x d]
  ext y
  constructor
  · rintro ⟨q, ⟨z, rfl⟩, rfl⟩
    refine ⟨OrientedDoubleTwistEmbedding.actualRepresentative x.m z, ⟨z, rfl⟩, ?_⟩
    change actualSourceAmbient x d _ = actualSourceAmbient x d
      (TwoTermRationalNumerator.spherePlaneMirror.symm (rawMirrorRepresentative x.m z))
    rw [rawMirrorRepresentative_point, Diffeomorph.symm_apply_apply]
  · rintro ⟨q, ⟨z, rfl⟩, rfl⟩
    refine ⟨rawMirrorRepresentative x.m z, ⟨z, rfl⟩, ?_⟩
    change actualSourceAmbient x d
      (TwoTermRationalNumerator.spherePlaneMirror.symm (rawMirrorRepresentative x.m z)) = _
    rw [rawMirrorRepresentative_point, Diffeomorph.symm_apply_apply]

abbrev ActualRawKnotComplement (m : ℕ) (hm : 0 < m) :=
  {q : Space // q ∉ positiveGeometricBoundarySet m hm}

/-- Literal raw reflected sphere map, with its original motion and chart. -/
def rawMirrorSpaceSphere (m : ℕ) (hm : 0 < m) : C(Space, S3) :=
  ⟨fun v => TwoTermRationalNumerator.spherePlaneMirror
      ((originalSphereMotion m hm).final.symm (OrientedSphereChart.chartMap v)),
    TwoTermRationalNumerator.spherePlaneMirror.continuous.comp
      ((originalSphereMotion m hm).final.symm.continuous.comp
        OrientedSphereChart.chartMap_contMDiff.continuous)⟩

private theorem rawMirrorSpaceSphere_not_knot (m : ℕ) (hm : 0 < m)
    (v : ActualRawKnotComplement m hm) :
    rawMirrorSpaceSphere m hm v.val ∉ range (rawMirrorRepresentative m) := by
  rintro ⟨t, ht⟩
  let q : PositiveCarrier m hm := DoubleTwistSeifertGenusUpper.boundaryEmbedding m hm t
  have hsurface : rawMirrorSpaceSphere m hm q =
      (targetSeifertSurface m hm).embedding q := by
    rw [targetSeifertSurface_embedding,
      DoubleTwistSeifertSphereBridge.originalEmbedding_same_pullback]
    rfl
  have hinj : Injective (rawMirrorSpaceSphere m hm) :=
    TwoTermRationalNumerator.spherePlaneMirror.injective.comp
      ((originalSphereMotion m hm).final.symm.injective.comp
        OrientedSphereChart.chartMap_injective)
  have he : (q : Space) = v.val := hinj
    (hsurface.trans (((targetSeifertSurface m hm).boundary_eq t).trans ht))
  have hb : (𝓡∂ 2).IsBoundaryPoint q := by
    change q ∈ (𝓡∂ 2).boundary
      (DoubleTwistSeifertGenusUpper.actualSurface m hm).core.carrier
    rw [←(DoubleTwistSeifertGenusUpper.actualSurface m hm).boundary.wholeBoundary]
    exact ⟨t, rfl⟩
  exact v.property (he ▸ (positiveCarrier_intrinsic_boundary_iff_geometry m hm q).mp hb)

/-- Same raw points enter the SAME actual SOURCE complement. -/
def actualSourceRawKnotInclusion (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    C(ActualRawKnotComplement x.m (source_positive x), Complement d.representative) where
  toFun v := ⟨actualSourceRawAmbient x d (rawMirrorSpaceSphere x.m (source_positive x) v.val), by
    intro hk
    exact rawMirrorSpaceSphere_not_knot x.m (source_positive x) v
      ((image_mem_iff (actualSourceRawAmbient x d).toHomeomorph
        (actualSourceRawAmbient_range x d) _).mp hk)⟩
  continuous_toFun := ((actualSourceRawAmbient x d).continuous.comp
    ((rawMirrorSpaceSphere x.m (source_positive x)).continuous.comp
      continuous_subtype_val)).subtype_mk _

/-- Reflection cancellation is an actual pointwise identity, not a knot convention. -/
theorem actualSourceRawKnotInclusion_point (x : TargetSpectralPoint)
    (d : SourceWorkingDisk x) (v : ActualRawKnotComplement x.m (source_positive x)) :
    (actualSourceRawKnotInclusion x d v : S3) = actualSourceAmbient x d
      ((originalSphereMotion x.m (source_positive x)).final.symm
        (OrientedSphereChart.chartMap v.val)) := by
  change actualSourceAmbient x d
    (TwoTermRationalNumerator.spherePlaneMirror.symm
      (TwoTermRationalNumerator.spherePlaneMirror _)) = _
  rw [Diffeomorph.symm_apply_apply]

theorem actualRawKnotComplement_isOpen (m : ℕ) (hm : 0 < m) :
    IsOpen {q : Space | q ∉ positiveGeometricBoundarySet m hm} := by
  have hclosed : IsClosed (positiveGeometricBoundarySet m hm) := by
    rw [←finalBoundary_range_eq_positiveGeometricBoundarySet m hm]
    exact (isCompact_range (finalBoundary_continuous m hm)).isClosed
  exact hclosed.isOpen_compl

#print axioms actualSourceAmbient_range
#print axioms actualSourceRawAmbient_range
#print axioms actualSourceRawKnotInclusion_point
#print axioms actualRawKnotComplement_isOpen
end KnotHolonomy.ContractRevision20261109.SourceRawComplementGeometry
