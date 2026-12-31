import Lean
import Lean.Util.CollectAxioms
import KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframe
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframeRegularity
import Mathlib.Geometry.Manifold.PartitionOfUnity
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

noncomputable section
open Set Filter Function Bundle MeasureTheory Manifold Matrix
open scoped _root_.Topology ENNReal BigOperators Matrix Matrix.Norms.Elementwise ContDiff Manifold InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis DiagonalCutoff
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyEndHasItsActualStrongL2Trace
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyCutCompletesInItsTrueZeroOrder
open KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace
open KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution
open KnotHolonomy.Family.KnotComplement
open FloerPerturbations FloerGeometricContracts FloerCriticalContracts BoundaryOrbifoldSobolev

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

universe u

/-- Exact old coframe expansion evaluated in the same original matrix fiber.
The scalar coefficients depend on y and its actual tangent only, not r. -/
noncomputable def actualOutgoingFixedTangentColorRead
    (Y : Representative) (ν : ℝ) (y : Complement Y) (w : TangentSpace (𝓡 3) y) :
    NativeBodySliceFiber →L[ℝ] Matrix2 :=
  ∑ i : Fin 3, patchedConeCoframe Y ν 1 y i w •
    (SU2HilbertTrace.toMatrix.comp
      ((ContinuousLinearMap.proj i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => SU2HilbertTrace.HilbertSU2)).toContinuousLinearMap))

theorem actualOutgoingFixedTangentColorRead_apply
    (Y : Representative) (ν : ℝ) (y : Complement Y) (w : TangentSpace (𝓡 3) y)
    (U : NativeBodySliceFiber) :
    actualOutgoingFixedTangentColorRead Y ν y w U =
      ∑ i : Fin 3, patchedConeCoframe Y ν 1 y i w • SU2HilbertTrace.toMatrix (U i) := by
  unfold actualOutgoingFixedTangentColorRead
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] <;> rfl

private theorem sameOriginalPositiveEndTimeMem (r : ℝ) (hr : 1 < r) :
    r ∈ Completion.PositiveTime := by
  change (0 : ℝ) < r
  exact (zero_lt_one : (0 : ℝ) < 1).trans hr

/-- Exact original boundary connection, extended only below the open analysis
threshold so that ordinary real-parameter differentiation can be expressed. -/
noncomputable def sameOriginalOutgoingBodyConnectionAtReal
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (a : CobordismPerturbations.ConnectionCore S)
    (R : CobordismPerturbations.EndRestrictionOutput S (CobordismPerturbations.coreConnection S a))
    (r : ℝ) : SmoothConnection (ASDGeometry.endKnot (K := K) true) := by
  classical
  exact if hr : (1 : ℝ) < r then
    let t : Completion.PositiveTime := ⟨r,sameOriginalPositiveEndTimeMem r hr⟩
    R.connection true t hr
  else S.boundary true

private theorem actual_original_normalized_rows_reconstruct_boundary_connection_difference
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (a : CobordismPerturbations.ConnectionCore S)
    (R : CobordismPerturbations.EndRestrictionOutput S (CobordismPerturbations.coreConnection S a))
    (hν : (ν : ℝ) ≠ 0) (t : Completion.PositiveTime) (ht : 1 < t.val)
    (y : Complement (ASDGeometry.endKnot (K := K) true)) (w : TangentSpace (𝓡 3) y) :
    actualOutgoingFixedTangentColorRead (ASDGeometry.endKnot (K := K) true) (ν : ℝ) y w
      (normalizedNativeBodySlice S a R t ht y) =
      (R.connection true t ht).val y w - (S.boundary true).val y w := by
  let Y := ASDGeometry.endKnot (K := K) true
  let T := (R.connection true t ht).val y - (S.boundary true).val y
  have hR (i : Fin 3) :
      SU2HilbertTrace.toMatrix ((normalizedNativeBodySlice S a R t ht y) i) =
        T (patchedConeFrame Y (ν : ℝ) 1 y i) := by
    unfold normalizedNativeBodySlice
    change SU2HilbertTrace.toMatrix (SU2HilbertTrace.toActual.symm
      ⟨T (patchedConeFrame Y (ν : ℝ) 1 y i),_⟩) = _
    rw [SU2HilbertTrace.toMatrix_symm]
  rw [actualOutgoingFixedTangentColorRead_apply]
  calc
    _ = ∑ i : Fin 3, patchedConeCoframe Y (ν : ℝ) 1 y i w •
        T (patchedConeFrame Y (ν : ℝ) 1 y i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hR i]
    _ = T (∑ i : Fin 3, patchedConeCoframe Y (ν : ℝ) 1 y i w •
        patchedConeFrame Y (ν : ℝ) 1 y i) := by simp only [map_sum,map_smul]
    _ = T w := congrArg T (patchedConeFrame_expansion Y hν 1 y w)

/-- Genuine application of B2790: for the very same outgoing body restriction,
the native connection evaluated on any fixed original tangent has the actual
mixed curvature plus covariant axial derivative. This is the all-tangent
source used on the smooth actual transport curves, not a new assumption on them. -/
theorem the_same_Rbody_has_its_actual_all_tangent_cartan_rate :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let G := S.completion
    let M := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) := fun q => S.bundle.normedFiber q
    letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) := fun q => S.bundle.hermitianFiber q
    letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) := fun q => S.bundle.realNormedFiber q
    letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := fun q => S.bundle.scalarTower q
    letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : M, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : MeasurableSpace M := borel M
    let Y := ASDGeometry.endKnot (K := K) true
    let B := Complement Y
    ∀ (ell k : ℕ) (hn : (ν : ℝ) ≠ 0) (A : SmoothConnection Y) (c : Core Y ν ell hn A k),
      coreConnection A c.val = S.boundary true →
      ∀ a : CobordismPerturbations.ConnectionCore S,
      ∃ (Rbody : CobordismPerturbations.EndRestrictionOutput S
          (CobordismPerturbations.coreConnection S a))
        (off : ∀ (y : B) (t : Completion.PositiveTime),
          ASDGeometry.openEndMap (d := disk) true (y.val,t) ∉ range (Completion.surfaceMap disk))
        (c₂ : CobordismPerturbations.EquationCore S),
        ∀ (t : Completion.PositiveTime) (ht : 1 < t.val) (y : B) (w : TangentSpace (𝓡 3) y),
          HasDerivAt (fun r => (sameOriginalOutgoingBodyConnectionAtReal S a Rbody r).val y w)
            (actualOutgoingFixedTangentColorRead Y (ν : ℝ) y w
              (actualMixedOutgoingEquationTape S c₂ off (t.val,y) +
                actualMixedOutgoingCovariantAxialTape S a Rbody off (t.val,y))) t.val := by
  intro K disk ν omega S hGeom hFrames
  classical
  let G := S.completion
  let M := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) := fun q => S.bundle.normedFiber q
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) := fun q => S.bundle.hermitianFiber q
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) := fun q => S.bundle.realNormedFiber q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := fun q => S.bundle.scalarTower q
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : M, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : MeasurableSpace M := borel M
  dsimp only
  intro ell k hn A c hCenter a
  let Y := ASDGeometry.endKnot (K := K) true
  obtain ⟨R,off,c₂,raw,F,hRaw,hMix,hDG,hRawLit,hPt,hTrace⟩ :=
    @the_same_original_body_trace_satisfies_its_actual_mixed_cartan_evolution
      K disk ν omega S hGeom hFrames ell k hn A c hCenter a
  refine ⟨R,off,c₂,?_⟩
  intro t ht y w
  let L := actualOutgoingFixedTangentColorRead Y (ν : ℝ) y w
  have hD := L.hasFDerivAt.comp_hasDerivAt t.val (hPt t ht y).2.1
  have hb := hD.add_const ((S.boundary true).val y w)
  refine hb.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  have hs' : (1 : ℝ) < s := hs
  have hpos : s ∈ Completion.PositiveTime := by
    change (0 : ℝ) < s
    exact (zero_lt_one : (0 : ℝ) < 1).trans hs'
  let ts : Completion.PositiveTime := ⟨s,hpos⟩
  have hR := actual_original_normalized_rows_reconstruct_boundary_connection_difference S a R hn ts hs y w
  have hs0 : F 0 s y = normalizedNativeBodySlice S a R ts hs y := (hPt ts hs y).1
  change (sameOriginalOutgoingBodyConnectionAtReal S a R s).val y w =
    L (F 0 s y) + (S.boundary true).val y w
  unfold sameOriginalOutgoingBodyConnectionAtReal
  rw [dite_eq_left hs', hs0]
  exact (sub_eq_iff_eq_add.mp hR.symm)

end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity
open Lean in
run_cmd do
  let n := ``the_same_Rbody_has_its_actual_all_tangent_cartan_rate
  let head := ``KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution.the_same_original_body_trace_satisfies_its_actual_mixed_cartan_evolution
  let some c := (← getEnv).find? n | throwError "original B2790 full native tangent receiver absent"
  let some v := c.value? (allowOpaque := true) | throwError "no native original all-tangent body value"
  let ax ← collectAxioms n
  let std := #[``Classical.choice, ``propext, ``Quot.sound]
  unless !c.type.hasSorry && !v.hasSorry && !v.hasMVar && ax.all std.contains do
    throwError "the actual all-tangent Cartan rate is not yet closed"
  let some app := v.find? (fun e => e.isApp && e.getAppFn.isConstOf head && e.getAppArgs.size ≥ 14) |
    throwError "the physical theorem did not use the actual B2790 14-argument same Rbody"
  logInfo m!"B2798_GENUINE_ORIGINAL_B2790_ALL_TANGENT argc={app.getAppArgs.size} STD3"
end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity


namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

universe v

/-- Original fixed tangent coframe reconstruction for any bounded matrix form. -/
private theorem actualOutgoingFixedTangentColorRead_reconstruct
    (Y : Representative) {ν : ℝ} (hν : ν ≠ 0) (y : Complement Y)
    (w : TangentSpace (𝓡 3) y) (U : NativeBodySliceFiber) (A : TangentSpace (𝓡 3) y →L[ℝ] Matrix2)
    (hU : ∀ i : Fin 3, SU2HilbertTrace.toMatrix (U i) = A (patchedConeFrame Y ν 1 y i)) :
    actualOutgoingFixedTangentColorRead Y ν y w U = A w := by
  rw [actualOutgoingFixedTangentColorRead_apply]
  calc
    _ = ∑ i : Fin 3, patchedConeCoframe Y ν 1 y i w • A (patchedConeFrame Y ν 1 y i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hU i]
    _ = A (∑ i : Fin 3, patchedConeCoframe Y ν 1 y i w • patchedConeFrame Y ν 1 y i) := by
      simp only [map_sum,map_smul]
    _ = A w := congrArg A (patchedConeFrame_expansion Y hν 1 y w)

private noncomputable def axialRightMinusLeftMatrixCLM (X : Matrix2) : Matrix2 →L[ℝ] Matrix2 :=
  ({ toFun := fun A => A * X - X * A
     map_add' := by intro A B; simp only [add_mul,mul_add]; abel
     map_smul' := by
       intro c A
       simp only [RingHom.id_apply,smul_mul_assoc,mul_smul_comm,smul_sub] } :
       Matrix2 →ₗ[ℝ] Matrix2).toContinuousLinearMap

/-- The actual spatial correction tape at arbitrary old spatial tangent is the
actual manifold derivative of the unchanged axial component plus the genuine
right-minus-left bracket with the SAME restricted connection. -/
theorem same_actual_Cartan_axial_tape_is_the_native_matrix_covariant_row
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{v} disk ν omega) (a : CobordismPerturbations.ConnectionCore S)
    (R : CobordismPerturbations.EndRestrictionOutput S (CobordismPerturbations.coreConnection S a))
    (off : ∀ (y : Complement (ASDGeometry.endKnot (K := K) true)) (t : Completion.PositiveTime),
      ASDGeometry.openEndMap (d := disk) true (y.val,t) ∉ range (Completion.surfaceMap disk))
    (hν : (ν : ℝ) ≠ 0) (t : Completion.PositiveTime) (ht : 1 < t.val)
    (y : Complement (ASDGeometry.endKnot (K := K) true)) (w : TangentSpace (𝓡 3) y) :
    let Y := ASDGeometry.endKnot (K := K) true
    let τ := sameOutwardAxialComponent S a off t
    let X := SU2HilbertTrace.toMatrix (τ y.val)
    let A := (R.connection true t ht).val y w
    actualOutgoingFixedTangentColorRead Y (ν : ℝ) y w
      (actualMixedOutgoingCovariantAxialTape S a R off (t.val,y)) =
      SU2HilbertTrace.toMatrix (mvfderiv (𝓡 3) τ y.val w) + (A * X - X * A) := by
  classical
  let Y := ASDGeometry.endKnot (K := K) true
  let τ := sameOutwardAxialComponent S a off t
  let X := SU2HilbertTrace.toMatrix (τ y.val)
  let A := (R.connection true t ht).val y
  let J : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y.val :=
    mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement Y → UnitS3) y
  have hJ (d : TangentSpace (𝓡 3) y) : J d = d := by
    exact congrArg (fun L : Model 3 →L[ℝ] Model 3 => L d)
      (OriginalASDRegularSourcePRO002NativeEndSpatialTangent.same_original_boundary_inclusion_derivative_is_identity Y y)
  let L : TangentSpace (𝓡 3) y →L[ℝ] Matrix2 :=
    (SU2HilbertTrace.toMatrix.comp ((mvfderiv (𝓡 3) τ y.val).comp J)) +
      (axialRightMinusLeftMatrixCLM X).comp A
  have hL (v : TangentSpace (𝓡 3) y) :
      L v = SU2HilbertTrace.toMatrix (mvfderiv (𝓡 3) τ y.val v) +
        (A v * X - X * A v) := by
    change SU2HilbertTrace.toMatrix (mvfderiv (𝓡 3) τ y.val (J v)) +
      (A v * X - X * A v) = _
    rw [hJ v]
  have hFrame (i : Fin 3) : SU2HilbertTrace.toMatrix
      (actualMixedOutgoingCovariantAxialTape S a R off (t.val,y) i) =
      L (patchedConeFrame Y (ν : ℝ) 1 y i) := by
    have he : actualMixedOutgoingCovariantAxialTape S a R off (t.val,y) i =
        sameOriginalSliceCovariantAxialColor S a R off t ht y i := by
      unfold actualMixedOutgoingCovariantAxialTape
      rw [dite_eq_left ht]
    rw [he,hL]
    change SU2HilbertTrace.toMatrix
        (mvfderiv (𝓡 3) τ y.val (patchedConeFrame Y (ν : ℝ) 1 y i) +
          SU2HilbertTrace.adjoint
            (tangentFormToSU2 (𝓡 3) (R.connection true t ht).val (R.connection true t ht).property.1
              y (patchedConeFrame Y (ν : ℝ) 1 y i)) (τ y.val)) = _
    rw [map_add,SU2HilbertTrace.toMatrix_adjoint] <;> rfl
  exact (actualOutgoingFixedTangentColorRead_reconstruct Y hν y w _ L hFrame).trans (hL w)


open private original_spatial_derivative_of_actual_axial_color from
  KnotHolonomy.ProofExecution20261113.OriginalBodyMixedCartanNativeGeometry

/-- The exact actual axial color at the fixed derivative center is smooth on
the original ambient spatial germ of every real point of the physical tube.
There is no assumption that this axial component vanishes. -/
theorem same_actual_body_axial_color_is_smooth_on_every_original_tube_germ
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{v} disk ν omega) (hS : S.GeometryConditions)
    (a : CobordismPerturbations.ConnectionCore S)
    (off : ∀ (y : Complement (ASDGeometry.endKnot (K := K) true)) (r : Completion.PositiveTime),
      ASDGeometry.openEndMap (d := disk) true (y.val,r) ∉ range (Completion.surfaceMap disk))
    (t : Completion.PositiveTime) (ht : 1 < t.val)
    (y : Complement (ASDGeometry.endKnot (K := K) true)) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ (sameOutwardAxialComponent S a off t) y.val := by
  let G := S.completion
  let M := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) := fun q => E.normedFiber q
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := fun q => E.hermitianFiber q
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) := fun q => E.realNormedFiber q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := fun q => E.scalarTower q
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : M, CompleteSpace (E.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  exact (original_spatial_derivative_of_actual_axial_color S hS a off t ht y (0 : Fin 3)).1

end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity
open Lean in
run_cmd do
  let std := #[``Classical.choice,``propext,``Quot.sound]
  for n in #[``same_actual_Cartan_axial_tape_is_the_native_matrix_covariant_row,
      ``same_actual_body_axial_color_is_smooth_on_every_original_tube_germ] do
    let some c := (← getEnv).find? n | throwError "original DG or exact axial gauge smoothness absent"
    let some e := c.value? (allowOpaque := true) | throwError "original DG or exact axial smoothness term absent"
    let a ← collectAxioms n
    unless !c.type.hasSorry && !e.hasSorry && !e.hasMVar && a.all std.contains do
      throwError m!"B2798 original tube Cotangent link not yet closed: {n}"
    logInfo m!"B2798_TRUE_NATIVE_DG_AND_AXIAL_TUBE_SMOOTH_STD3 {n}"
end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

set_option maxHeartbeats 700000

namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

universe u
attribute [local instance] LieRing.ofAssociativeRing
open KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyEndHasItsActualStrongL2Trace
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
open Pro002Resume.OriginalEndColorSmoothRead Pro002Resume.OriginalEndSmoothMap
  Pro002Resume.OriginalEndJointNativeDirections
open KnotHolonomy.ProofExecution20261113.LiteralJetReadout
open private same_body_core_rows_give_jointly_smooth_original_products
  same_native_core_zeroth_slot_is_original_normalized_B1754_slice
  actual_body_native_axial_has_genuine_vector_derivative
  actual_original_smooth_adjoint_tensor_evaluation_along_native_map
  from KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace
open private actualMixedOutgoingEquationTape_positive_literal
  from KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution

/-- The compact-tube rows are the actual same pointwise jet of the restricted
connection, smooth in the unchanged joint positive-time cylinder. Here the
B1754 read and the input restriction agree by the original uniqueness field. -/
theorem same_Rbody_value_and_time_jet_are_the_original_joint_framed_rows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (a : CobordismPerturbations.ConnectionCore S)
    (R : CobordismPerturbations.EndRestrictionOutput S (CobordismPerturbations.coreConnection S a))
    (off : ∀ (y : Complement (ASDGeometry.endKnot (K := K) true)) (r : Completion.PositiveTime),
      ASDGeometry.openEndMap (d := disk) true (y.val,r) ∉ range (Completion.surfaceMap disk))
    (hn : (ν : ℝ) ≠ 0) :
    let Y := ASDGeometry.endKnot (K := K) true
    let B := Complement Y
    ∃ U₀ U₁ : B × Completion.PositiveTime → NativeBodySliceFiber,
      ContMDiff Completion.ambientEndModel 𝓘(ℝ,NativeBodySliceFiber) ∞ U₀ ∧
      ContMDiff Completion.ambientEndModel 𝓘(ℝ,NativeBodySliceFiber) ∞ U₁ ∧
      ∀ (r : Completion.PositiveTime) (hr : 1 < r.val) (y : B) (w : TangentSpace (𝓡 3) y),
        (R.connection true r hr).val y w =
          actualOutgoingFixedTangentColorRead Y (ν : ℝ) y w (U₀ (y,r)) + (S.boundary true).val y w ∧
        HasDerivAt (fun s => (sameOriginalOutgoingBodyConnectionAtReal S a R s).val y w)
          (actualOutgoingFixedTangentColorRead Y (ν : ℝ) y w (U₁ (y,r))) r.val := by
  classical
  let G := S.completion
  let M := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) := fun q => S.bundle.normedFiber q
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) := fun q => S.bundle.hermitianFiber q
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) := fun q => S.bundle.realNormedFiber q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := fun q => S.bundle.scalarTower q
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : M, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let Y := ASDGeometry.endKnot (K := K) true
  let B := Complement Y
  obtain ⟨U₀,hs₀,hU₀⟩ := same_body_core_rows_give_jointly_smooth_original_products S hGeom a off 0
  obtain ⟨U₁,hs₁,hU₁⟩ := same_body_core_rows_give_jointly_smooth_original_products S hGeom a off 1
  obtain ⟨R₀,hR₀⟩ := same_native_core_zeroth_slot_is_original_normalized_B1754_slice S hGeom a off
  have h0 (r : Completion.PositiveTime) (hr : 1 < r.val) (y : B) :
      sameCoreAxialCoefficient S a off 0 r.val y = normalizedNativeBodySlice S a R r hr y := by
    have hEq : R₀.connection true r hr = R.connection true r hr :=
      R.unique true r hr _ (R₀.equation true r hr)
    refine (hR₀ r hr y).trans ?_
    let Mk (C : SmoothConnection Y) : NativeBodySliceFiber := WithLp.toLp 2 (fun i : Fin 3 =>
      let w := patchedConeFrame Y (ν : ℝ) 1 y i
      SU2HilbertTrace.toActual.symm ⟨C.val y w - (S.boundary true).val y w,
        su2.sub_mem (C.property.1 y w) ((S.boundary true).property.1 y w)⟩)
    change Mk (R₀.connection true r hr) = Mk (R.connection true r hr)
    exact congrArg Mk hEq
  have hValue (r : Completion.PositiveTime) (hr : 1 < r.val) (y : B) (w : TangentSpace (𝓡 3) y) :
      (R.connection true r hr).val y w =
        actualOutgoingFixedTangentColorRead Y (ν : ℝ) y w (sameCoreAxialCoefficient S a off 0 r.val y)
          + (S.boundary true).val y w := by
    rw [h0 r hr y]
    exact sub_eq_iff_eq_add.mp
      (actual_original_normalized_rows_reconstruct_boundary_connection_difference S a R hn r hr y w).symm
  refine ⟨U₀,U₁,hs₀,hs₁,?_⟩
  intro r hr y w
  refine ⟨by simpa only [hU₀ y r hr] using hValue r hr y w,?_⟩
  let L := actualOutgoingFixedTangentColorRead Y (ν : ℝ) y w
  have hj := actual_body_native_axial_has_genuine_vector_derivative S hGeom a off 0 (by decide) r hr y
  have hj' : HasDerivAt (fun s => sameCoreAxialCoefficient S a off 0 s y)
      (sameCoreAxialCoefficient S a off 1 r.val y) r.val := hj
  have hd := (L.hasFDerivAt.comp_hasDerivAt r.val hj').add_const ((S.boundary true).val y w)
  rw [hU₁ y r hr] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with s hs
  let u : Completion.PositiveTime := ⟨s,sameOriginalPositiveEndTimeMem s hs⟩
  have hs' : (1 : ℝ) < s := hs
  have heq : sameOriginalOutgoingBodyConnectionAtReal S a R s = R.connection true u hs' := by
    unfold sameOriginalOutgoingBodyConnectionAtReal
    exact dite_eq_left hs'
  exact (congrArg (fun C : SmoothConnection Y => C.val y w) heq).trans (hValue u hs' y w)

end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

universe u
open Pro002Resume.OriginalEndColorSmoothRead Pro002Resume.OriginalEndSmoothMap
  Pro002Resume.OriginalEndJointNativeDirections
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndFiberRead
open KnotHolonomy.ProofExecution20261113.LiteralJetReadout
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyEndHasItsActualStrongL2Trace

open private actual_original_smooth_adjoint_tensor_evaluation_along_native_map
  from KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace
open private actualMixedOutgoingEquationTape_positive_literal
  from KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution

/-- Same rank-two core, same native time-first ordered slots, same Hilbert color.
The genuine smooth representative is obtained before any compact tube cutoff. -/
theorem same_original_mixed_Cartan_read_has_its_joint_smooth_physical_representative
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (c : CobordismPerturbations.EquationCore S)
    (off : ∀ (y : Complement (ASDGeometry.endKnot (K := K) true)) (r : Completion.PositiveTime),
      ASDGeometry.openEndMap (d := disk) true (y.val,r) ∉ range (Completion.surfaceMap disk)) :
    let B := Complement (ASDGeometry.endKnot (K := K) true)
    ∃ F : B × Completion.PositiveTime → NativeBodySliceFiber,
      ContMDiff Completion.ambientEndModel 𝓘(ℝ,NativeBodySliceFiber) ∞ F ∧
      ∀ (y : B) (t : Completion.PositiveTime) (_ht : 1 < t.val),
        actualMixedOutgoingEquationTape S c off (t.val,y) = F (y,t) := by
  classical
  let G := S.completion
  let M := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) := fun q => S.bundle.normedFiber q
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) := fun q => S.bundle.hermitianFiber q
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) := fun q => S.bundle.realNormedFiber q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := fun q => S.bundle.scalarTower q
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : M, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : MeasurableSpace M := borel M
  let Y := ASDGeometry.endKnot (K := K) true
  let B := Complement Y
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hGeom.metric.1
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let I := AdjointModelIdentification.modelIdentification.val
  let q := actualEndMap G true
  let tag (i : Fin 3) (l : Fin 2) : Fin 4 := ![0,i.succ] l
  let W (p : B × Completion.PositiveTime) (i : Fin 4) : TangentSpace (𝓡 4) (q p) :=
    ASDGeometry.endVector G true (p.1.val,p.2) (actual_boundary_cylinder_is_off_surface G true p)
      (actualBoundaryCylinderDirection true (ν : ℝ) 1 p i)
  let V (i : Fin 3) (p : B × Completion.PositiveTime) := c.val.val (q p) (fun l => W p (tag i l))
  let v (p : B × Completion.PositiveTime) : NativeBodySliceFiber :=
    WithLp.toLp 2 (fun i : Fin 3 => I (originalActualAdjointEndCoefficient E true (q p) (V i p)))
  have hcolor (i : Fin 3) : ContMDiff Completion.ambientEndModel 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (fun p : B × Completion.PositiveTime => v p i) := by
    have hNative := actual_original_smooth_adjoint_tensor_evaluation_along_native_map
      E J Completion.ambientEndModel c.val.val c.val.property.1
      q (actualEndMap_smooth G true) (fun l p => W p (tag i l))
      (fun l => actual_end_directions_are_jointly_native_smooth G true hν.ne' 1 (tag i l))
    exact original_end_color_of_native_smooth_map Completion.ambientEndModel E J true
      q (V i) hNative (actualEndMap_lies_in_original_end_framing E true)
  have hvec : ContMDiff Completion.ambientEndModel 𝓘(ℝ,Fin 3 → SU2HilbertTrace.HilbertSU2) ∞
      (fun p : B × Completion.PositiveTime => fun i => v p i) := contMDiff_pi_space.mpr hcolor
  have hto : ContDiff ℝ ∞ (@WithLp.toLp 2 (Fin 3 → SU2HilbertTrace.HilbertSU2)) :=
    PiLp.contDiff_toLp
  have hv : ContMDiff Completion.ambientEndModel 𝓘(ℝ,NativeBodySliceFiber) ∞ v := hto.contMDiff.comp hvec
  let f := actualMixedOutgoingEquationTape S c off
  have hRead (y : B) (t : Completion.PositiveTime) (ht : 1 < t.val) : f (t.val,y) = v (y,t) := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => SU2HilbertTrace.HilbertSU2)).injective
    funext i
    change f (t.val,y) i = v (y,t) i
    rw [actualMixedOutgoingEquationTape_positive_literal S c off y t ht i]
    rw [original_actual_adjoint_end_coefficient_linear_full_value]
    change I (originalActualAdjointEndCoefficient E true (q (y,t))
        (c.val.val (q (y,t)) ![actualEndMetricFrame S true (y.val,t) (off y t) 1 0,
          actualEndMetricFrame S true (y.val,t) (off y t) 1 i.succ])) =
      I (originalActualAdjointEndCoefficient E true (q (y,t)) (V i (y,t)))
    apply congrArg (fun args : Fin 2 → TangentSpace (𝓡 4) (q (y,t)) =>
      I (originalActualAdjointEndCoefficient E true (q (y,t)) (c.val.val (q (y,t)) args)))
    funext l
    refine Fin.cases ?_ (fun j : Fin 1 => ?_) l
    · rfl
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
  exact ⟨v,hv,hRead⟩

end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

open KnotHolonomy.Analysis.SU2BoundaryPlane KnotHolonomy.Dots.Development.BoundaryTransport
open CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualActiveCurveSupport
open private testNormSquare_support_of_zero_off
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients

/-- The true finite native coframe evaluates a joint smooth color row on
the original tangent-bundle germ. Neither space nor coefficient is replaced. -/
theorem actualOutgoingFixedTangentColorRead_contMDiff
    {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (IP : ModelWithCorners ℝ E H) [TopologicalSpace P] [ChartedSpace H P]
    (Y : Representative) {ν : ℝ} (hn : ν ≠ 0)
    (e : P → TangentBundle (𝓡 3) (Complement Y)) (U : P → NativeBodySliceFiber)
    (he : ContMDiff IP (𝓡 3).tangent ∞ e)
    (hU : ContMDiff IP 𝓘(ℝ,NativeBodySliceFiber) ∞ U) :
    ContMDiff IP 𝓘(ℝ,Matrix2) ∞
      (fun p => actualOutgoingFixedTangentColorRead Y ν (e p).proj (e p).2 (U p)) := by
  simp only [actualOutgoingFixedTangentColorRead_apply]
  apply contMDiff_finsetSum
  intro i _
  let L : NativeBodySliceFiber →L[ℝ] Matrix2 := SU2HilbertTrace.toMatrix.comp
       ((ContinuousLinearMap.proj i).comp
         (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => SU2HilbertTrace.HilbertSU2)).toContinuousLinearMap)
  exact ((patchedConeCoframe_contMDiff Y hn 1 i).comp he).smul (L.contDiff.contMDiff.comp hU)

/-- One scalar cutoff, identically one on the actual compact tube support.
It is used only on the testing form, not on the body connection or its axial component. -/
theorem original_compact_tube_support_has_a_unit_testing_cutoff
    {Y : Representative} (C : Set (Complement Y)) (hC : IsCompact C) :
    ∃ χ : Complement Y → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ χ ∧ IsCompact (tsupport χ) ∧ (∀ p ∈ C, χ p = 1) := by
  let : LocallyCompactSpace (Complement Y) := (complement_isOpen Y).locallyCompactSpace
  let : SigmaCompactSpace (Complement Y) := inferInstance
  obtain ⟨V,hV,hCV,_hVU,hCompactV⟩ := exists_open_between_and_isCompact_closure hC isOpen_univ (subset_univ C)
  have hCV' : closure C ⊆ V := by simpa only [hC.isClosed.closure_eq] using hCV
  obtain ⟨χ,hSmooth,_hRange,hSupport,hOne⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (𝓡 3) (n := (⊤ : ℕ∞)) hV isClosed_closure hCV'
  refine ⟨χ,hSmooth,?_,fun p hp => (hOne p).mp (subset_closure hp)⟩
  rw [tsupport,hSupport]
  exact hCompactV

/-- A smooth physical color row gives an actual compact test connection in
the old carrier, valued in genuine su2 at every tangent, with the exact
row on every tube point where the chosen cutoff is one. -/
theorem original_physical_mixed_color_row_has_a_smooth_compact_test
    {Y : Representative} {ν : ℕ} (hn : (ν : ℝ) ≠ 0)
    (χ : Complement Y → ℝ) (hχ : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ χ)
    (hComp : IsCompact (tsupport χ))
    (U : Complement Y → NativeBodySliceFiber) (hU : ContMDiff (𝓡 3) 𝓘(ℝ,NativeBodySliceFiber) ∞ U) :
    ∃ F : SmoothConnection Y,
      (∀ (y : Complement Y) (w : TangentSpace (𝓡 3) y), F.val y w =
        χ y • actualOutgoingFixedTangentColorRead Y (ν : ℝ) y w (U y)) ∧
      HasCompactSupport (testNormSquare ν F) := by
  let Fm : TangentMatrixForm (𝓡 3) (M := Complement Y) := fun y =>
    χ y • (∑ i : Fin 3, (patchedConeCoframe Y (ν : ℝ) 1 y i).smulRight (SU2HilbertTrace.toMatrix (U y i)))
  have hFm (y : Complement Y) (w : TangentSpace (𝓡 3) y) :
      Fm y w = χ y • actualOutgoingFixedTangentColorRead Y (ν : ℝ) y w (U y) := by
    simp only [Fm,actualOutgoingFixedTangentColorRead_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply]
  have hSU (y : Complement Y) (w : TangentSpace (𝓡 3) y) : Fm y w ∈ su2 := by
    rw [hFm,actualOutgoingFixedTangentColorRead_apply]
    exact su2.smul_mem (χ y) (su2.sum_mem fun i _ => su2.smul_mem _ (SU2HilbertTrace.toActual (U y i)).property)
  have hP : ContMDiff (𝓡 3).tangent (𝓡 3) ∞
      (fun z : TangentBundle (𝓡 3) (Complement Y) => z.proj) := contMDiff_proj _
  have hU' := hU.comp hP
  have hs := actualOutgoingFixedTangentColorRead_contMDiff (𝓡 3).tangent Y hn id
    (fun z : TangentBundle (𝓡 3) (Complement Y) => U z.proj) contMDiff_id hU'
  let F : SmoothConnection Y := ⟨Fm,hSU,by
    simp only [hFm]
    exact (hχ.comp hP).smul hs⟩
  have hz (y : Complement Y) (hy : y ∉ tsupport χ) (w : TangentSpace (𝓡 3) y) :
      F.val y w = 0 := by
    change Fm y w = _
    rw [hFm,image_eq_zero_of_notMem_tsupport hy,zero_smul]
  exact ⟨F,hFm,(testNormSquare_support_of_zero_off ν F hComp hz).1⟩

end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity
