import KnotHolonomy.FullContracts20261013.ASDSetup

/-!
Literal end-slice restriction from the actual P003 input. These results use
the original completion, both actual end maps, and the original boundary
matrix. They do not assert a full-axis killing-frame connection extension.
No normal-form premise or substitute atlas is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryConnectionRestriction
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotComplement

universe u
variable {K : Representative} {d : ImmersedDisk K}

/-- The actual three-dimensional boundary point at the original end time. -/
def endPosition (side : Bool) (t : Completion.PositiveTime)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) :
    UnitS3 × Completion.PositiveTime := (q.val, t)

theorem endPosition_not_surface (G : Completion.Geometry d) (side : Bool)
    (t : Completion.PositiveTime)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) :
    ASDGeometry.openEndMap (d := d) side (endPosition side t q) ∉
      range (Completion.surfaceMap d) := by
  intro h
  cases side with
  | false =>
    have hp : endPosition false t q ∈
        Completion.innerOpenEnd d ⁻¹' range (Completion.surfaceMap d) := h
    rw [G.innerOpenEnd_surface_preimage] at hp
    exact q.property hp
  | true =>
    have hp : endPosition true t q ∈
        Completion.outerOpenEnd d ⁻¹' range (Completion.surfaceMap d) := h
    rw [G.outerOpenEnd_surface_preimage] at hp
    exact q.property hp

/-- This uses the actual open complement inclusion, with its own differential. -/
def boundaryInclusionDerivativeEquiv (side : Bool)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) :
    TangentSpace (𝓡 3) q ≃L[ℝ] TangentSpace (𝓡 3) q.val :=
  (LinearMap.linearEquivOfInjective
    (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : Complement (ASDGeometry.endKnot (K := K) side) → UnitS3) q).toLinearMap
    ((inclusion (ASDGeometry.endKnot (K := K) side)).isImmersion.mfderiv_injective
      (by simp) q) rfl).toContinuousLinearEquiv

/-- The true spatial end tangent, with zero outward temporal component. -/
def endSpatialLift (side : Bool) (t : Completion.PositiveTime)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (v : TangentSpace (𝓡 3) q) :
    TangentSpace Completion.ambientEndModel (endPosition side t q) :=
  (boundaryInclusionDerivativeEquiv side q v, 0)

@[simp] theorem endSpatialLift_snd (side : Bool) (t : Completion.PositiveTime)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (v : TangentSpace (𝓡 3) q) : (endSpatialLift side t q v).2 = 0 := rfl

@[simp] theorem endBoundaryPoint_endPosition (G : Completion.Geometry d) (side : Bool)
    (t : Completion.PositiveTime)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) :
    ASDGeometry.endBoundaryPoint G side (endPosition side t q)
      (endPosition_not_surface G side t q) = q := rfl

/-- The inverse in the original endSpatialVector is used only after proving
invertibility of the actual inclusion derivative. -/
@[simp] theorem endSpatialVector_endSpatialLift (G : Completion.Geometry d) (side : Bool)
    (t : Completion.PositiveTime)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (v : TangentSpace (𝓡 3) q) :
    ASDGeometry.endSpatialVector G side (endPosition side t q)
      (endPosition_not_surface G side t q) (endSpatialLift side t q v) = v := by
  have hi : (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : Complement (ASDGeometry.endKnot (K := K) side) → UnitS3) q).IsInvertible :=
    ⟨boundaryInclusionDerivativeEquiv side q, rfl⟩
  apply hi.inverse_apply_eq.mpr
  rfl

/-- Actual inclusion into the four-dimensional complement, not an invented end. -/
def endSlice (G : Completion.Geometry d) (side : Bool) (t : Completion.PositiveTime)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) : ASDGeometry.Complement G :=
  ASDGeometry.endPoint G side (endPosition side t q) (endPosition_not_surface G side t q)

/-- The hS.end equation restricted to a literal original boundary tangent.
The remaining derivative is exactly the original endSection derivative. -/
theorem actualEndSpatialConnection {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (t : Completion.PositiveTime) (ht : 1 < t.val)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (v : TangentSpace (𝓡 3) q) (s : ASDConfiguration.Section S.bundle)
    (hs : ASDConfiguration.SmoothSection S.bundle s) :
    ASDReference.endCoefficient S.bundle side (endSlice S.completion side t q)
      (S.reference.val.val s (endSlice S.completion side t q)
        (ASDGeometry.endVector S.completion side (endPosition side t q)
          (endPosition_not_surface S.completion side t q) (endSpatialLift side t q v))) =
      mvfderiv Completion.ambientEndModel (ASDReference.endSection S.bundle side s)
        (endPosition side t q) (endSpatialLift side t q v) +
      WithLp.toLp 2 (fun i => ∑ j : Fin 2,
        ((S.boundary side).val q v) i j *
          ASDReference.endSection S.bundle side s (endPosition side t q) j) := by
  simpa only [endSlice, endBoundaryPoint_endPosition, endSpatialVector_endSpatialLift] using
    hS.ends side s hs (endPosition side t q) ht
      (endPosition_not_surface S.completion side t q) (endSpatialLift side t q v)

/-- The exact same end slice carries the original boundary cone inner product. -/
theorem actualEndSpatialMetric {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (t : Completion.PositiveTime) (ht : 1 < t.val)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (v w : TangentSpace (𝓡 3) q) :
    S.metricData.metric.tensor (endSlice S.completion side t q)
      (ASDGeometry.endVector S.completion side (endPosition side t q)
        (endPosition_not_surface S.completion side t q) (endSpatialLift side t q v))
      (ASDGeometry.endVector S.completion side (endPosition side t q)
        (endPosition_not_surface S.completion side t q) (endSpatialLift side t q w)) =
      KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner
        (ASDGeometry.endKnot (K := K) side) (n : ℝ) q v w := by
  simpa only [endSlice, endBoundaryPoint_endPosition, endSpatialVector_endSpatialLift,
    endSpatialLift_snd, zero_mul, zero_add] using
    hS.metric.2.2 side (endPosition side t q) ht
      (endPosition_not_surface S.completion side t q)
      (endSpatialLift side t q v) (endSpatialLift side t q w)

/-- The original singular-surface point at a prescribed end and time. -/
def endSurfacePoint (side : Bool) (t : Completion.PositiveTime) (c : Circle) :
    Completion.Surface d :=
  if side then Completion.outerOpenSurfaceEnd d (c, t)
  else Completion.innerOpenSurfaceEnd d (c, t)

theorem surfaceMap_endSurfacePoint (side : Bool) (t : Completion.PositiveTime)
    (c : Circle) :
    Completion.surfaceMap d (endSurfacePoint (d := d) side t c) =
      ASDGeometry.openEndMap (d := d) side ((ASDGeometry.endKnot (K := K) side) c, t) := by
  cases side <;>
    simp [endSurfacePoint, ASDGeometry.openEndMap, ASDGeometry.endKnot,
      Completion.outerOpenSurfaceEnd, Completion.innerOpenSurfaceEnd,
      Completion.outerOpenEnd, Completion.innerOpenEnd]

theorem normalUniformizingCoordinates_axis (n : ℕ) (z : Model 4)
    (h2 : z 2 = 0) (h3 : z 3 = 0) :
    ASDGeometry.normalUniformizingCoordinates n z = z := by
  have hn : ASDGeometry.normalProjection z = 0 := by
    ext i
    fin_cases i <;>
      simp [ASDGeometry.normalProjection, EuclideanSpace.inner_eq_star_dotProduct,
        h2, h3]
  rw [ASDGeometry.normalUniformizingCoordinates, hn]
  simp only [KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap,
    norm_zero, zero_smul, map_zero, add_zero]
  ext i
  fin_cases i <;>
    simp [ASDGeometry.tangentialProjection, EuclideanSpace.inner_eq_star_dotProduct,
      h2, h3]

/-- A genuine full 4D cover connection is anchored over every actual boundary
axis point. This locates the required slice problem in the GIVEN atlas; it
does not identify a 3D slice with a coordinate hyperplane. -/
theorem actualEndAxisCoverConnection {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (t : Completion.PositiveTime) (c : Circle) :
    let a := endSurfacePoint (d := d) side t c
    let C := S.atlas.charts a
    ∃ (z : Model 4)
      (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel),
      z 2 = 0 ∧ z 3 = 0 ∧
      z ∈ ASDGeometry.uniformizingSource S.completion n C.chart ∧
      ASDGeometry.uniformizingMap S.completion n C.chart z =
        ASDGeometry.openEndMap (d := d) side ((ASDGeometry.endKnot (K := K) side) c, t) ∧
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint
        S.reference.val.val S.nativeAdjoint B := by
  dsimp only
  let a := endSurfacePoint (d := d) side t c
  let C := S.atlas.charts a
  let z := C.chart.chart.symm (Completion.surfaceMap d a)
  have htgt : Completion.surfaceMap d a ∈ C.chart.chart.target := S.atlas.covers_surface a
  have hz : z ∈ C.chart.chart.source := C.chart.chart.map_target htgt
  have heq : C.chart.chart z = Completion.surfaceMap d a := C.chart.chart.right_inv htgt
  have ha : C.chart.chart z ∈ range (Completion.surfaceMap d) := by
    rw [heq]
    exact mem_range_self a
  have hn := (C.chart.surface_iff z hz).mp ha
  have hu := normalUniformizingCoordinates_axis n z hn.1 hn.2
  obtain ⟨B, hB⟩ := hS.coverConnection a
  refine ⟨z, B, hn.1, hn.2, ?_, ?_, hB⟩
  · change ASDGeometry.normalUniformizingCoordinates n z ∈ C.chart.chart.source
    rw [hu]
    exact hz
  · change C.chart.chart (ASDGeometry.normalUniformizingCoordinates n z) = _
    rw [hu, heq]
    exact surfaceMap_endSurfacePoint side t c

#print axioms actualEndSpatialConnection
#print axioms actualEndSpatialMetric
#print axioms actualEndAxisCoverConnection

end KnotHolonomy.ContractRevision20261125.P003.BoundaryConnectionRestriction
