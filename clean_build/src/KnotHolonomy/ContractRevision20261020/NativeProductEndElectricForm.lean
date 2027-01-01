import KnotHolonomy.ContractRevision20261020.NativeProductEndAdjointFrame
import KnotHolonomy.ContractRevision20261020.NativeProductEndVectorEquiv
import KnotHolonomy.ContractRevision20261020.NativeOriginalProductEndASDRows
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! The electric field is the contraction of the SAME actual original
curvature with the literal outward-time vector.  It is a one-form on the
original boundary-knot complement, in the very Hilbert fiber used by the
native three-dimensional Hessian.  Its ASD rows are supplied by the
original solution, with the original orientation sign retained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeProductEndElectricForm
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint EndpointIndexContracts
open NativeProductEndTangentBasis NativeProductEndVectorEquiv NativeProductEndAdjointFrame
open NativeOriginalProductEndASDRows NativeOriginalContinuousCurvature
open NativeEndTranslation

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- The spatial vector is the differential of the original boundary
inclusion followed by the original endVector. -/
def nativeProductEndSpatialLift (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    TangentSpace (𝓡 3) (ASDGeometry.endBoundaryPoint G side p hp) →L[ℝ]
      TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp) :=
  (nativeProductEndVectorLinear G side p hp).comp
    ((ContinuousLinearMap.inl ℝ (TangentSpace (𝓡 3) p.1) ℝ).comp
      (mfderiv (𝓡 3) (𝓡 3)
        (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
          (ASDGeometry.endKnot (K := K) side) → UnitS3)
        (ASDGeometry.endBoundaryPoint G side p hp)))

theorem nativeProductEndSpatialLift_apply (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (X : TangentSpace (𝓡 3) (ASDGeometry.endBoundaryPoint G side p hp)) :
    nativeProductEndSpatialLift (G := G) side p hp X =
      ASDGeometry.endVector G side p hp
        ((mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
            (ASDGeometry.endKnot (K := K) side) → UnitS3)
          (ASDGeometry.endBoundaryPoint G side p hp)) X,0) := rfl

variable (E : FramedSU2Bundle.{u} d G)

/-- Literal contraction with the actual time vector, followed by the
original unitary end-frame identification.  No independent field is
selected, and no component of the curvature is changed. -/
def nativeProductEndElectricForm (F : ASDClosedGraph.TwoForm E) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    TangentSpace (𝓡 3) (ASDGeometry.endBoundaryPoint G side p hp) →L[ℝ]
      SU2HilbertTrace.HilbertSU2 :=
  let q := ASDGeometry.endPoint G side p hp
  (nativeProductEndHilbertFrame E side p hp).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((F q).toContinuousMultilinearMap.toContinuousLinearMap
      (fun _ => ASDGeometry.endVector G side p hp (0,1)) 1).comp
      (nativeProductEndSpatialLift (G := G) side p hp))

theorem nativeProductEndElectricForm_apply (F : ASDClosedGraph.TwoForm E) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (X : TangentSpace (𝓡 3) (ASDGeometry.endBoundaryPoint G side p hp)) :
    nativeProductEndElectricForm E F side p hp X =
      nativeProductEndHilbertFrame E side p hp
        (F (ASDGeometry.endPoint G side p hp)
          ![ASDGeometry.endVector G side p hp (0,1),
            nativeProductEndSpatialLift (G := G) side p hp X]) := by
  let q := ASDGeometry.endPoint G side p hp
  let e0 := ASDGeometry.endVector G side p hp (0,1)
  let eX := nativeProductEndSpatialLift (G := G) side p hp X
  change nativeProductEndHilbertFrame E side p hp
    (F q (Function.update (fun _ : Fin 2 => e0) 1 eX)) =
    nativeProductEndHilbertFrame E side p hp (F q ![e0,eX])
  have h : Function.update (fun _ : Fin 2 => e0) 1 eX = ![e0,eX] := by
    funext i
    fin_cases i <;> simp
  rw [h]

theorem nativeProductEndElectricForm_frame (F : ASDClosedGraph.TwoForm E)
    (nu : ℕ) (z₀ : Circle) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (i : Fin 3) :
    nativeProductEndElectricForm E F side p hp
      (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀
        (ASDGeometry.endBoundaryPoint G side p hp) i) =
      nativeProductEndHilbertFrame E side p hp
        (F (ASDGeometry.endPoint G side p hp)
          ![actualProductEndFrame G nu z₀ side p hp 0,
            actualProductEndFrame G nu z₀ side p hp i.succ]) := by
  rw [nativeProductEndElectricForm_apply]
  rfl

theorem nativeProductEndElectricForm_frame_norm (F : ASDClosedGraph.TwoForm E)
    (nu : ℕ) (z₀ : Circle) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (i : Fin 3) :
    ‖nativeProductEndElectricForm E F side p hp
      (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀
        (ASDGeometry.endBoundaryPoint G side p hp) i)‖ =
      ‖F (ASDGeometry.endPoint G side p hp)
        ![actualProductEndFrame G nu z₀ side p hp 0,
          actualProductEndFrame G nu z₀ side p hp i.succ]‖ := by
  rw [nativeProductEndElectricForm_frame]
  exact (nativeProductEndHilbertFrame E side p hp).norm_map _

/-- The time-dependent one-form has the original boundary complement
as its domain.  Its values are definitionally the electric contraction
above, and its source point is the literal pair `(x,t)`. -/
def nativeProductEndElectricField (F : ASDClosedGraph.TwoForm E) (side : Bool)
    (t : Completion.PositiveTime)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) :
    TangentSpace (𝓡 3) x →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
  nativeProductEndElectricForm E F side (x.val,t)
    ((nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property)

theorem nativeProductEndElectricField_apply (F : ASDClosedGraph.TwoForm E) (side : Bool)
    (t : Completion.PositiveTime)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (X : TangentSpace (𝓡 3) x) :
    nativeProductEndElectricField E F side t x X =
      nativeProductEndElectricForm E F side (x.val,t)
        ((nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property) X := rfl

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

local instance nativeElectricFormMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- Actual original solutions supply the electric/spatial ASD relation
for this one-form on one common full-measure physical set.  The one-form
and both spatial curvature terms use exactly the SAME regular F. -/
theorem canonicalOriginalRegularCurvature_electric_ASD
    (hAbelian : AbelianBoundary S) (u : S.Solution) :
    ∀ᵐ q ∂S.measure, ∀ (z₀ : Circle) (side : Bool)
      (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val → q = ASDGeometry.endPoint S.completion side p hp → ∀ i : Fin 3,
      let F := canonicalOriginalRegularCurvature S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint
        hS.volume S.order hS.order_admissible u
      let e := actualProductEndFrame S.completion nu z₀ side p hp
      let sigma := actualProductEndOrientationSign S.completion nu z₀ side p hp
      nativeProductEndElectricForm S.bundle F side p hp
          (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀
            (ASDGeometry.endBoundaryPoint S.completion side p hp) i) +
        sigma • nativeProductEndHilbertFrame S.bundle side p hp
          (F (ASDGeometry.endPoint S.completion side p hp)
            ![e (coneHodgeFirst i).succ,e (coneHodgeSecond i).succ]) = 0 := by
  filter_upwards [canonicalOriginalRegularCurvature_actual_product_end_rows S hS hAbelian u]
    with q hq z₀ side p hp ht hpoint i
  have h := (hq z₀ side p hp ht hpoint i).1
  dsimp only at h ⊢
  rw [nativeProductEndElectricForm_frame]
  have hh := congrArg (nativeProductEndHilbertFrame S.bundle side p hp) h
  simpa only [map_add,map_smul,map_zero] using hh

#print axioms nativeProductEndElectricForm_apply
#print axioms nativeProductEndElectricForm_frame_norm
#print axioms canonicalOriginalRegularCurvature_electric_ASD

end KnotHolonomy.ContractRevision20261020.NativeProductEndElectricForm
