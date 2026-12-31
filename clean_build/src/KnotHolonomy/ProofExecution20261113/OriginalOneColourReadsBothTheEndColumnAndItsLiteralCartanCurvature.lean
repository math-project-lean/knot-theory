import KnotHolonomy.ProofExecution20261113.OriginalEveryInvertibleEndChartReadsTheseSameColumnsAndTheNativeCurvature
import KnotHolonomy.ProofExecution20261113.OriginalOneFixedQuaternionReadIsIsometricOnAllFourActualEndRows

noncomputable section

open Set Filter Function Manifold Bundle Matrix ContinuousLinearMap
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.ProofExecution20261113
open B2853NativeDeterminantFrame

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 95000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 2200000

open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open scoped BigOperators InnerProductSpace
open private endSlice from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

open OriginalEveryInvertibleEndChartReadsTheseSameColumnsAndTheNativeCurvature
open private literal_action hilbert_read_norm from
  KnotHolonomy.ProofExecution20261113.OriginalOneFixedQuaternionReadIsIsometricOnAllFourActualEndRows
open private endUnitary endUnitary_apply endMatrix endMatrix_action slice_off_axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

namespace KnotHolonomy.ProofExecution20261113.OriginalOneColourReadsBothTheEndColumnAndItsLiteralCartanCurvature

universe u

private theorem coefficients_cover_the_model
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)) :
    let q := ASDGeometry.endPoint G side p hp
    ∀ v : SU2Model, ∃ s : E.Fiber q, ASDReference.endCoefficient E side q s = v := by
  intro q v
  let L := endUnitary E side p hp
  refine ⟨L.symm v, ?_⟩
  exact (endUnitary_apply E side p hp (L.symm v)).trans (L.apply_symm_apply v)

/-- Test the two operators on every vector in the model using the same unitary.
The candidate M need not come with a Lie algebra membership proof. -/
private theorem unique_matrix_of_end_action
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
    let q := ASDGeometry.endPoint G side p hp
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ (a : ASDAdjoint.Fiber E q) (M : Matrix2),
      (∀ s : E.Fiber q, op M (ASDReference.endCoefficient E side q s) =
        ASDReference.endCoefficient E side q (ASDAdjoint.AdjointFiber.toEnd _ a s)) →
      M = SU2HilbertTrace.toMatrix
        (AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficientLinear E side q a)) := by
  intro p hp q op a M hM
  apply op.injective
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨s, hs⟩ := coefficients_cover_the_model E side p hp v
  rw [← hs]
  exact (hM s).trans (literal_action E side p hp a s).symm

/-- The connection increment is evaluated at the supplied physical end point.
No conversion of its positive time to a slice parameter is needed. -/
private theorem read_increment_at_end_point
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
    let q := ASDGeometry.endPoint G side p hp
    ∀ a : ASDAdjoint.Fiber E q,
      endMatrix E side p hp a =
        SU2HilbertTrace.toMatrix (AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficientLinear E side q a)) := by
  intro p hp q a
  exact unique_matrix_of_end_action E side p hp a (endMatrix E side p hp a)
    (endMatrix_action E side p hp a)

private theorem slice_has_actual_point
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool)
    (q : ASDGeometry.Complement G)
    (hq : ∃ r : Completion.PositiveTime,
      ∃ x : Complement (ASDGeometry.endKnot (K := K) side), q = endSlice G side r x) :
    ∃ (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
      q = ASDGeometry.endPoint G side p hp := by
  obtain ⟨r, x, hx⟩ := hq
  exact ⟨(x.val, r), slice_off_axis G side r x, hx⟩

/-- The same value of the adjoint readout gives the Hilbert and quaternion
norms and characterizes the full column action throughout the end image. -/
private theorem read_on_slice_image :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool),
    ∀ (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let G := S.completion
    let E := S.bundle
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let U := {q : P | ∃ r : Completion.PositiveTime,
      ∃ x : Complement (ASDGeometry.endKnot (K := Knot) side), q = endSlice G side r x}
    let Y := fun (q : P) (a : ASDAdjoint.Fiber E q) =>
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear E side q a)
    (∀ q ∈ U, ∀ a : ASDAdjoint.Fiber E q,
      ‖Y q a‖ = ‖a‖ ∧
      ‖ψ (SU2HilbertTrace.toMatrix (Y q a))‖ = ‖a‖ ∧
      ∀ M : Matrix2, (∀ s : E.Fiber q,
        op M (ASDReference.endCoefficient E side q s) =
          ASDReference.endCoefficient E side q (ASDAdjoint.AdjointFiber.toEnd _ a s)) →
        M = SU2HilbertTrace.toMatrix (Y q a)) := by
  intro Knot disk ν omega S side ψ hψ
  let G := S.completion
  let E := S.bundle
  let P := ASDGeometry.Complement G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  let _ : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  let _ : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  let _ : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  let _ : ∀ q : P, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let Y := fun (q : P) (a : ASDAdjoint.Fiber E q) =>
    AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear E side q a)
  refine fun q hq => ?_
  obtain ⟨p, hp, rfl⟩ := slice_has_actual_point G side q hq
  intro a
  obtain ⟨R, hR, _, _⟩ :=
    same_original_end_fiber_coefficient_has_its_actual_isometric_inverse S side p hp
  have hnorm : ‖Y (ASDGeometry.endPoint G side p hp) a‖ = ‖a‖ :=
    (congrArg norm (hR a).symm).trans (R.norm_map a)
  refine ⟨hnorm, ?_, ?_⟩
  · exact (hilbert_read_norm ψ hψ _).trans hnorm
  · exact unique_matrix_of_end_action E side p hp a

/-- A single choice of C serves every smooth core and every invertible chart.
The action on the original fibers fixes every Cartan matrix in that chart. -/
theorem one_colour_reads_both_the_end_column_and_its_literal_cartan_curvature :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool),
    S.GeometryConditions →
    ∀ (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let G := S.completion
    let E := S.bundle
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let U := {q : P | ∃ r : Completion.PositiveTime,
      ∃ x : Complement (ASDGeometry.endKnot (K := Knot) side), q = endSlice G side r x}
    let Y := fun (q : P) (a : ASDAdjoint.Fiber E q) =>
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear E side q a)
    (∀ q ∈ U, ∀ a : ASDAdjoint.Fiber E q,
      ‖Y q a‖ = ‖a‖ ∧
      ‖ψ (SU2HilbertTrace.toMatrix (Y q a))‖ = ‖a‖ ∧
      ∀ M : Matrix2, (∀ s : E.Fiber q,
        op M (ASDReference.endCoefficient E side q s) =
          ASDReference.endCoefficient E side q (ASDAdjoint.AdjointFiber.toEnd _ a s)) →
        M = SU2HilbertTrace.toMatrix (Y q a)) ∧
    ∃ C : ASDConfiguration.SmoothSU2Connection E → ∀ p : P, TangentSpace (𝓡 4) p → Matrix2,
      (∀ (α : CobordismPerturbations.ConnectionCore S)
        (A : ASDConfiguration.SmoothSU2Connection E),
        A.val.val = CobordismPerturbations.coreConnection S α →
        ∀ (p : UnitS3 × Completion.PositiveTime)
          (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
          1 < p.2.val →
          ∀ v : TangentSpace Completion.ambientEndModel p,
          let q := ASDGeometry.endPoint S.completion side p hp
          let V := ASDGeometry.endVector S.completion side p hp v
          C A q V =
            (S.boundary side).val (ASDGeometry.endBoundaryPoint S.completion side p hp)
              (ASDGeometry.endSpatialVector S.completion side p hp v) +
            SU2HilbertTrace.toMatrix (Y q (α.val.val q ![V]))) ∧
      ∀ (A : ASDConfiguration.SmoothSU2Connection E) (F : ASDClosedGraph.TwoForm E),
        ASDClosedGraph.CurvatureRepresents E A.val.val F →
        let I := 𝓘(ℝ, Model 4)
        ∀ (φ : Model 4 → P) (O : Set (Model 4)),
          IsOpen O → ContMDiffOn I (𝓡 4) ∞ φ O → MapsTo φ O U →
          (∀ y ∈ O, (mfderiv I (𝓡 4) φ y).IsInvertible) →
          ∀ z ∈ O, ∃ A₁ : Model 4 → Model 4 →L[ℝ] Matrix2,
            ContDiffAt ℝ ∞ A₁ z ∧
            (∀ᶠ y in 𝓝 z, ∀ v, A₁ y v = C A (φ y) (mfderiv I (𝓡 4) φ y v)) ∧
            ∀ v w : Model 4,
              matrixFormCurvature A₁ z v w =
                SU2HilbertTrace.toMatrix (Y (φ z)
                  (F (φ z) ![mfderiv I (𝓡 4) φ z v, mfderiv I (𝓡 4) φ z w])) := by
  intro Knot disk ν omega S side hG ψ hψ
  let G := S.completion
  let E := S.bundle
  let P := ASDGeometry.Complement G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  let _ : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  let _ : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  let _ : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  let _ : ∀ q : P, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  have hRead := read_on_slice_image S side ψ hψ
  obtain ⟨C, hIncrement, hCartan⟩ :=
    every_invertible_end_chart_reads_these_same_columns_and_the_native_curvature S side hG
  refine ⟨hRead, C, ?_, ?_⟩
  · intro α A hA p hp ht v q V
    refine (hIncrement α A hA p hp ht v).trans ?_
    exact congrArg
      (fun M : Matrix2 =>
        (S.boundary side).val (ASDGeometry.endBoundaryPoint S.completion side p hp)
          (ASDGeometry.endSpatialVector S.completion side p hp v) + M)
      (read_increment_at_end_point E side p hp (α.val.val q ![V]))
  · intro A F hF I φ O hO hφ hInto hInv z hz
    obtain ⟨A₁, hSmooth, hNear, hAction⟩ :=
      hCartan A F hF φ O hO hφ hInto hInv z hz
    refine ⟨A₁, hSmooth, hNear, ?_⟩
    intro v w
    let a := F (φ z) ![mfderiv I (𝓡 4) φ z v, mfderiv I (𝓡 4) φ z w]
    have hUnique := (hRead (φ z) (hInto hz) a).2.2
    exact hUnique (matrixFormCurvature A₁ z v w) (hAction v w)

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool),
    S.GeometryConditions →
    ∀ (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let G := S.completion
    let E := S.bundle
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let U := {q : P | ∃ r : Completion.PositiveTime,
      ∃ x : Complement (ASDGeometry.endKnot (K := Knot) side), q = endSlice G side r x}
    let Y := fun (q : P) (a : ASDAdjoint.Fiber E q) =>
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear E side q a)
    (∀ q ∈ U, ∀ a : ASDAdjoint.Fiber E q,
      ‖Y q a‖ = ‖a‖ ∧
      ‖ψ (SU2HilbertTrace.toMatrix (Y q a))‖ = ‖a‖ ∧
      ∀ M : Matrix2, (∀ s : E.Fiber q,
        op M (ASDReference.endCoefficient E side q s) =
          ASDReference.endCoefficient E side q (ASDAdjoint.AdjointFiber.toEnd _ a s)) →
        M = SU2HilbertTrace.toMatrix (Y q a)) ∧
    ∃ C : ASDConfiguration.SmoothSU2Connection E → ∀ p : P, TangentSpace (𝓡 4) p → Matrix2,
      (∀ (α : CobordismPerturbations.ConnectionCore S)
        (A : ASDConfiguration.SmoothSU2Connection E),
        A.val.val = CobordismPerturbations.coreConnection S α →
        ∀ (p : UnitS3 × Completion.PositiveTime)
          (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
          1 < p.2.val →
          ∀ v : TangentSpace Completion.ambientEndModel p,
          let q := ASDGeometry.endPoint S.completion side p hp
          let V := ASDGeometry.endVector S.completion side p hp v
          C A q V =
            (S.boundary side).val (ASDGeometry.endBoundaryPoint S.completion side p hp)
              (ASDGeometry.endSpatialVector S.completion side p hp v) +
            SU2HilbertTrace.toMatrix (Y q (α.val.val q ![V]))) ∧
      ∀ (A : ASDConfiguration.SmoothSU2Connection E) (F : ASDClosedGraph.TwoForm E),
        ASDClosedGraph.CurvatureRepresents E A.val.val F →
        let I := 𝓘(ℝ, Model 4)
        ∀ (φ : Model 4 → P) (O : Set (Model 4)),
          IsOpen O → ContMDiffOn I (𝓡 4) ∞ φ O → MapsTo φ O U →
          (∀ y ∈ O, (mfderiv I (𝓡 4) φ y).IsInvertible) →
          ∀ z ∈ O, ∃ A₁ : Model 4 → Model 4 →L[ℝ] Matrix2,
            ContDiffAt ℝ ∞ A₁ z ∧
            (∀ᶠ y in 𝓝 z, ∀ v, A₁ y v = C A (φ y) (mfderiv I (𝓡 4) φ y v)) ∧
            ∀ v w : Model 4,
              matrixFormCurvature A₁ z v w =
                SU2HilbertTrace.toMatrix (Y (φ z)
                  (F (φ z) ![mfderiv I (𝓡 4) φ z v, mfderiv I (𝓡 4) φ z w])) := one_colour_reads_both_the_end_column_and_its_literal_cartan_curvature.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneColourReadsBothTheEndColumnAndItsLiteralCartanCurvature
