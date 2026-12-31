import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndFiberRead

noncomputable section
open Set Function Bundle
open scoped Manifold BigOperators
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace Pro002Resume.OriginalEndFirstDerivativeEnergy
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- The literal original native endpoint section followed by the fixed
adjoint-model identification used by the same boundary Hessian. -/
def endCoefficient (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool)
    (T : ASDAdjoint.Section S.bundle)
    (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) :
    SU2HilbertTrace.HilbertSU2 :=
  AdjointModelIdentification.modelIdentification.val
    (originalModelAdjointCoefficientRetraction
      ((originalActualAdjointEndSection S.bundle side T p).restrictScalars ℝ))

/-- A thin name for the actual boundary covariant directional derivative.
This is exactly the original endpoint connection expression. -/
def boundaryCovariantRead (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool)
    (T : ASDAdjoint.Section S.bundle)
    (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
      Set.range (Completion.surfaceMap disk))
    (w : TangentSpace Completion.ambientEndModel p) : SU2HilbertTrace.HilbertSU2 :=
  mvfderiv Completion.ambientEndModel (endCoefficient S side T) p w +
    SU2HilbertTrace.adjoint
      (GaugeGeometry.tangentFormToSU2 (𝓡 3) (S.boundary side).val
        (S.boundary side).property.1 (ASDGeometry.endBoundaryPoint S.completion side p hp)
          (ASDGeometry.endSpatialVector S.completion side p hp w))
      (endCoefficient S side T p)

/-- The same actual endpoint coefficient is an isometry. Therefore both
zeroth value and first covariant directional derivative have exactly the
original boundary color norms. No Lp admission or inverse regularity is used. -/
theorem original_end_first_derivative_has_exact_forward_norm
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (side : Bool) (T : ASDAdjoint.Section S.bundle)
    (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T)
    (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
      Set.range (Completion.surfaceMap disk))
    (w : TangentSpace Completion.ambientEndModel p) :
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let q := ASDGeometry.endPoint S.completion side p hp
  ‖T q‖ = ‖endCoefficient S side T p‖ ∧
    ‖S.nativeAdjoint.val T q (ASDGeometry.endVector S.completion side p hp w)‖ =
      ‖boundaryCovariantRead S side T p hp w‖ := by
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let q := ASDGeometry.endPoint S.completion side p hp
  change ‖T q‖ = ‖endCoefficient S side T p‖ ∧
    ‖S.nativeAdjoint.val T q (ASDGeometry.endVector S.completion side p hp w)‖ =
      ‖boundaryCovariantRead S side T p hp w‖
  obtain ⟨R,hR,_,_⟩ :=
    OriginalASDRegularSourcePRO002NativeEndFiberRead.same_original_end_fiber_coefficient_has_its_actual_isometric_inverse
      S side p hp
  have hNative :=
    OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection.the_native_adjoint_reference_derivative_is_the_literal_boundary_hilbert_connection_on_the_same_end
      S hGeom side T hT p ht hp w
  have hValue : R (T q) = endCoefficient S side T p :=
    (hR (T q)).trans hNative.1.symm
  have hDerivative :
      R (S.nativeAdjoint.val T q (ASDGeometry.endVector S.completion side p hp w)) =
        boundaryCovariantRead S side T p hp w :=
    (hR _).trans hNative.2
  exact ⟨(R.norm_map (T q)).symm.trans (congrArg norm hValue),
    (R.norm_map _).symm.trans (congrArg norm hDerivative)⟩

/-- The actual spatial pullback annihilates every pure-time direction. -/
theorem actual_endSpatialVector_time_zero
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool)
    (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
      Set.range (Completion.surfaceMap disk)) (t : ℝ) :
    ASDGeometry.endSpatialVector S.completion side p hp (0,t) = 0 := by
  dsimp only [ASDGeometry.endSpatialVector]
  exact map_zero _

/-- The same boundary covariant derivative in the actual temporal direction
is the literal ordinary derivative of the actual normalized end coefficient. -/
theorem boundaryCovariantRead_time
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool)
    (T : ASDAdjoint.Section S.bundle)
    (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
      Set.range (Completion.surfaceMap disk)) (t : ℝ) :
    boundaryCovariantRead S side T p hp (0,t) =
      mvfderiv Completion.ambientEndModel (endCoefficient S side T) p (0,t) := by
  simp [boundaryCovariantRead, actual_endSpatialVector_time_zero]

/-- Exact finite-frame energy before any integration or choice of frame.
Subsequent metric-frame identification can use this without assuming that
an inverse output already belongs to the original measured source domain. -/
theorem original_end_first_derivative_frame_energy
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (side : Bool) (T : ASDAdjoint.Section S.bundle)
    (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T)
    (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
      Set.range (Completion.surfaceMap disk))
    (n : ℕ) (w : Fin n → TangentSpace Completion.ambientEndModel p) :
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let q := ASDGeometry.endPoint S.completion side p hp
  ∑ j : Fin n, ‖S.nativeAdjoint.val T q
      (ASDGeometry.endVector S.completion side p hp (w j))‖ ^ 2 =
    ∑ j : Fin n, ‖boundaryCovariantRead S side T p hp (w j)‖ ^ 2 := by
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg (fun r : ℝ => r ^ 2)
    (original_end_first_derivative_has_exact_forward_norm S hGeom side T hT p ht hp (w j)).2

end Pro002Resume.OriginalEndFirstDerivativeEnergy
