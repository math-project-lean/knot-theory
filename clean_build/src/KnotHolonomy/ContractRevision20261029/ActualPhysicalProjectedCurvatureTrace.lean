import KnotHolonomy.ContractRevision20261029.ActualPhysicalReducedLocalCoefficient
import KnotHolonomy.ContractRevision20261029.ActualNormalCurvatureResidue
import Mathlib.LinearAlgebra.Trace

/-!
The projected physical curvature trace is the scalar action on the SAME
original reduced line. The original local unit and Hermitian projection
formula are reused. The last theorem evaluates the genuine ambient Cartan
curvature on the constructed physical local unit, without assigning a scalar
curvature or changing the physical ambient connection.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineLocalCoordinates
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedProjectionRegularity
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientDirectionalPotential
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureFiber
open KnotHolonomy.ContractRevision20261029.ActualParallelReductionCurvature
open KnotHolonomy.ContractRevision20261029.ActualNormalCurvatureResidue
open KnotHolonomy.ContractRevision20261029.ActualPhysicalReducedLocalCoefficient

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalProjectedCurvatureTrace
universe u

private theorem trace_comp_of_projectionFormula {V : Type u}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (P T : V →ₗ[ℂ] V) (u : V) (hP : ∀ v, P v = inner ℂ u v • u) :
    LinearMap.trace ℂ V (T.comp P) = inner ℂ u (T u) := by
  have h : T.comp P = (innerSL ℂ u).toLinearMap.smulRight (T u) := by
    ext v
    simp only [LinearMap.comp_apply, hP, map_smul, LinearMap.smulRight_apply,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply]
  rw [h, LinearMap.trace_smulRight]
  rfl

variable {K : Representative} {d : ImmersedDisk K}
    (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)

local instance actualAmbientFinite (q : Ambient d) : FiniteDimensional ℂ (E.AmbientFiber q) :=
  FiniteDimensional.of_injective (ambientFiberCoordinates E q).toLinearMap
    (ambientFiberCoordinates E q).injective

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)

variable (e : letI := G.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- For every actual ambient endomorphism, the ORIGINAL projected trace is
its physical scalar coefficient on the original normalized reduced unit. -/
theorem trace_comp_surfaceProjection
    (j : Fin 2) (p : Surface d) (hp : p ∈ actualGenericReducedFrameDomain G E R e j)
    (T : E.AmbientFiber (surfaceMap d p) →ₗ[ℂ] E.AmbientFiber (surfaceMap d p)) :
    LinearMap.trace ℂ (E.AmbientFiber (surfaceMap d p))
      (T.comp (surfaceProjection E R p).toLinearMap) =
        inner ℂ (actualGenericReducedLocalUnit G E R e j p)
          (T (actualGenericReducedLocalUnit G E R e j p)) := by
  exact trace_comp_of_projectionFormula _ T _
    (actualGenericSurfaceProjection_localFormula G E R e j p hp)

/-- Range preservation identifies the literal vector action with the SAME
projected trace; the scalar is not chosen independently. -/
theorem surfaceUnit_action_eq_trace
    (j : Fin 2) (p : Surface d) (hp : p ∈ actualGenericReducedFrameDomain G E R e j)
    (T : E.AmbientFiber (surfaceMap d p) →ₗ[ℂ] E.AmbientFiber (surfaceMap d p))
    (hT : surfaceProjection E R p (T (actualGenericReducedLocalUnit G E R e j p)) =
      T (actualGenericReducedLocalUnit G E R e j p)) :
    T (actualGenericReducedLocalUnit G E R e j p) =
      LinearMap.trace ℂ (E.AmbientFiber (surfaceMap d p))
        (T.comp (surfaceProjection E R p).toLinearMap) •
          actualGenericReducedLocalUnit G E R e j p := by
  rw [trace_comp_surfaceProjection G E R e j p hp T]
  rw [← actualGenericSurfaceProjection_localFormula G E R e j p hp]
  exact hT.symm

/-- The already proved native projection identity covers every actual
tangent pair, through the existing genuine smooth extension construction. -/
theorem physicalCurvature_projection_all_tangents
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B) (hP : ParallelReduction E R B)
    (q : R.neighborhood) (hqe : q.val ∈ e.baseSet)
    (v w : letI := G.ambientCharts; TangentSpace (𝓡 4) q.val)
    (z : E.AmbientFiber q.val) :
    actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 q.val hqe v w
        (R.projection q z) =
      R.projection q
        (actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 q.val hqe v w z) := by
  have h := physicalCurvature_projection G E e R B hB hSU2 hP q hqe
    (actualAmbientGlobalTangentExtension G q.val v) (actualAmbientGlobalTangentExtension G q.val w)
    (actualAmbientGlobalTangentExtension_smooth G q.val v)
    (actualAmbientGlobalTangentExtension_smooth G q.val w) z
  simpa only [actualAmbientGlobalTangentExtension_at] using h

/-- The actual physical curvature acts on the ORIGINAL reduced unit by its
literal projected complex trace. All original tangent pairs are retained. -/
theorem physicalCurvature_surfaceUnit_trace
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B) (hP : ParallelReduction E R B)
    (j : Fin 2) (p : Surface d) (hp : p ∈ actualGenericReducedFrameDomain G E R e j)
    (hpe : surfaceMap d p ∈ e.baseSet)
    (v w : letI := G.ambientCharts; TangentSpace (𝓡 4) (surfaceMap d p)) :
    let T := actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2
      (surfaceMap d p) hpe v w
    T (actualGenericReducedLocalUnit G E R e j p) =
      LinearMap.trace ℂ (E.AmbientFiber (surfaceMap d p))
        (T.toLinearMap.comp (surfaceProjection E R p).toLinearMap) •
          actualGenericReducedLocalUnit G E R e j p := by
  let T := actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2
    (surfaceMap d p) hpe v w
  apply surfaceUnit_action_eq_trace G E R e j p hp T.toLinearMap
  let q : R.neighborhood := ⟨surfaceMap d p, R.contains_surface (mem_range_self p)⟩
  have h := physicalCurvature_projection_all_tangents G E R e B hB hSU2 hP
    q hpe v w (actualGenericReducedLocalUnit G E R e j p)
  change T (surfaceProjection E R p (actualGenericReducedLocalUnit G E R e j p)) =
    surfaceProjection E R p (T (actualGenericReducedLocalUnit G E R e j p)) at h
  rw [actualGenericSurfaceProjection_fixes_range G E R p _
    (actualGenericReducedLocalUnit_mem G E R e j p)] at h
  exact h.symm

/-- The genuine Cartan curvature of the constructed physical ambient unit
has exactly the projected physical trace coefficient. This is the native
operator-to-reduced-line scalar bridge used before pulling back to the surface. -/
theorem ambientCurvatureAction_unit_trace
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B) (hP : ParallelReduction E R B)
    (j : Fin 2) (p : Surface d) (hp : p ∈ actualGenericReducedFrameDomain G E R e j)
    (hpe : surfaceMap d p ∈ e.baseSet)
    (X Y : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y)) :
    ambientCurvatureAction E B X Y (ambientReducedUnit G E R e j) (surfaceMap d p) =
      LinearMap.trace ℂ (E.AmbientFiber (surfaceMap d p))
        ((actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2
          (surfaceMap d p) hpe (X (surfaceMap d p)) (Y (surfaceMap d p))).toLinearMap.comp
          (surfaceProjection E R p).toLinearMap) •
        actualGenericReducedLocalUnit G E R e j p := by
  rw [ambientCurvatureAction_eq_physical G E e B hB hSU2
    (ambientReducedFrameDomain G E R e j) (ambientReducedFrameDomain_open G E R e j)
    (ambientReducedUnit G E R e j) (ambientReducedUnit_smoothOn G E R e j)
    X Y hX hY (surfaceMap d p) ((ambientReducedFrameDomain_surface G E R e j p).mpr hp) hpe,
    ambientReducedUnit_surface G E R e j p]
  exact physicalCurvature_surfaceUnit_trace G E R e B hB hSU2 hP j p hp hpe _ _

#print axioms trace_comp_surfaceProjection
#print axioms surfaceUnit_action_eq_trace
#print axioms physicalCurvature_projection_all_tangents
#print axioms physicalCurvature_surfaceUnit_trace
#print axioms ambientCurvatureAction_unit_trace
end KnotHolonomy.ContractRevision20261029.ActualPhysicalProjectedCurvatureTrace
end
