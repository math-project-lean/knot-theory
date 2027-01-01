import KnotHolonomy.ContractRevision20261029.ActualPhysicalLineCoefficientCurvature

/-!
The bulk mixed Chern--Weil term uses the projected physical curvature over
the WHOLE normal neighborhood, not only on the surface. Here the same actual
ambient unit and native local coefficient are used to identify tr(F_B P)
with their true Cartan differential at every point of their actual domain.
The rank-one projection formula is derived from the original Hermitian,
idempotent and rank-one conditions; no extra diagonal frame is imposed.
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
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientDirectionalPotential
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureFiber
open KnotHolonomy.ContractRevision20261029.ActualNormalCurvatureResidue
open KnotHolonomy.ContractRevision20261029.ActualPhysicalReducedLocalCoefficient
open KnotHolonomy.ContractRevision20261029.ActualPhysicalReducedCoefficientRegularity
open KnotHolonomy.ContractRevision20261029.ActualPhysicalProjectedCurvatureTrace
open KnotHolonomy.ContractRevision20261029.ActualPhysicalLineCoefficientCurvature

namespace KnotHolonomy.ContractRevision20261029.ActualAmbientReducedCurvatureTrace
universe u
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

/-- The literal original ambient projection is the rank-one projection onto
the SAME actual normalized unit at every point of its ambient chart. -/
theorem ambientProjection_localFormula
    (j : Fin 2) (q : R.neighborhood)
    (hq : q.val ∈ ambientReducedFrameDomain G E R e j) (v : E.AmbientFiber q.val) :
    R.projection q v = inner ℂ (ambientReducedUnit G E R e j q.val) v •
      ambientReducedUnit G E R e j q.val := by
  let u := ambientReducedUnit G E R e j q.val
  have hu_fixed : R.projection q u = u := ambientReducedUnit_fixed G E R e j q
  have hu_mem : u ∈ LinearMap.range (R.projection q).toLinearMap := ⟨u,hu_fixed⟩
  have hu_norm : ‖u‖ = 1 := ambientReducedUnit_norm G E R e j q.val hq
  have hu_ne : u ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hu_norm
    exact zero_ne_one hu_norm
  have hr : LinearMap.range (R.projection q).toLinearMap = ℂ ∙ u :=
    _root_.eq_span_singleton_of_mem_of_finrank_eq_one (R.rank_one q) hu_mem hu_ne
  have hPv : R.projection q v ∈ ℂ ∙ u := hr ▸
    (show R.projection q v ∈ LinearMap.range (R.projection q).toLinearMap from ⟨v,rfl⟩)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hPv
  have hi := R.hermitian q u v
  rw [hu_fixed, ← hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm] at hi
  have hcoef : inner ℂ u v = c := by simpa using hi
  change R.projection q v = inner ℂ u v • u
  rw [← hc, hcoef]

/-- The same intrinsic projected trace throughout the normal neighborhood. -/
theorem trace_comp_ambientProjection
    (j : Fin 2) (q : R.neighborhood)
    (hq : q.val ∈ ambientReducedFrameDomain G E R e j)
    (T : E.AmbientFiber q.val →ₗ[ℂ] E.AmbientFiber q.val) :
    LinearMap.trace ℂ (E.AmbientFiber q.val) (T.comp (R.projection q).toLinearMap) =
      inner ℂ (ambientReducedUnit G E R e j q.val)
        (T (ambientReducedUnit G E R e j q.val)) := by
  let u := ambientReducedUnit G E R e j q.val
  have h : T.comp (R.projection q).toLinearMap =
      (innerSL ℂ u).toLinearMap.smulRight (T u) := by
    ext v
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      ambientProjection_localFormula G E R e j q hq, map_smul,
      LinearMap.smulRight_apply, innerSL_apply_apply, u]
  rw [h, LinearMap.trace_smulRight]
  rfl

variable (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B) (hP : ParallelReduction E R B)
include hB hSU2 hP

/-- Actual physical curvature acts on the original ambient unit by the
literal projected trace at every normal-neighborhood point and tangent pair. -/
theorem physicalCurvature_ambientUnit_trace
    (j : Fin 2) (q : R.neighborhood)
    (hq : q.val ∈ ambientReducedFrameDomain G E R e j)
    (v w : letI := G.ambientCharts; TangentSpace (𝓡 4) q.val) :
    let T := actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 q.val hq.2.1 v w
    T (ambientReducedUnit G E R e j q.val) =
      LinearMap.trace ℂ (E.AmbientFiber q.val) (T.toLinearMap.comp (R.projection q).toLinearMap) •
        ambientReducedUnit G E R e j q.val := by
  dsimp only
  rw [trace_comp_ambientProjection G E R e j q hq]
  have h := physicalCurvature_projection_all_tangents G E R e B hB hSU2 hP
    q hq.2.1 v w (ambientReducedUnit G E R e j q.val)
  rw [ambientReducedUnit_fixed G E R e j q] at h
  exact h.trans (ambientProjection_localFormula G E R e j q hq _)

/-- Native Cartan curvature of the actual unit on its FULL ambient domain. -/
theorem ambientCurvatureAction_ambientUnit_trace
    (j : Fin 2) (q : R.neighborhood)
    (hq : q.val ∈ ambientReducedFrameDomain G E R e j)
    (X Y : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y)) :
    ambientCurvatureAction E B X Y (ambientReducedUnit G E R e j) q.val =
      LinearMap.trace ℂ (E.AmbientFiber q.val)
        ((actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 q.val hq.2.1
          (X q.val) (Y q.val)).toLinearMap.comp (R.projection q).toLinearMap) •
        ambientReducedUnit G E R e j q.val := by
  rw [ambientCurvatureAction_eq_physical G E e B hB hSU2
    (ambientReducedFrameDomain G E R e j) (ambientReducedFrameDomain_open G E R e j)
    (ambientReducedUnit G E R e j) (ambientReducedUnit_smoothOn G E R e j)
    X Y hX hY q.val hq hq.2.1]
  exact physicalCurvature_ambientUnit_trace G E R e B hB hSU2 hP j q hq _ _

/-- The full actual local Cartan differential is tr(F_B P) on every point
of the same ambient reduced chart, not only on the surface. -/
theorem physicalLocalCoefficient_cartan_eq_trace_on_neighborhood
    (j : Fin 2) (q : R.neighborhood)
    (hq : q.val ∈ ambientReducedFrameDomain G E R e j)
    (X Y : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y)) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    mvfderiv (𝓡 4) (fun y => physicalLocalCoefficient G E R e B j y (Y y)) q.val (X q.val) -
      mvfderiv (𝓡 4) (fun y => physicalLocalCoefficient G E R e B j y (X y)) q.val (Y q.val) -
      physicalLocalCoefficient G E R e B j q.val
        (_root_.VectorField.mlieBracket (𝓡 4) X Y q.val) =
      LinearMap.trace ℂ (E.AmbientFiber q.val)
        ((actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 q.val hq.2.1
          (X q.val) (Y q.val)).toLinearMap.comp (R.projection q).toLinearMap) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h := physical_unit_curvature_cartan G E R e B hB hSU2 hP j X Y hX hY q.val hq
  rw [ambientCurvatureAction_ambientUnit_trace G E R e B hB hSU2 hP j q hq X Y hX hY] at h
  have hc := congrArg (fun z => inner ℂ (ambientReducedUnit G E R e j q.val) z) h
  simpa [inner_smul_right, inner_self_eq_norm_sq_to_K,
    ambientReducedUnit_norm G E R e j q.val hq] using hc.symm

#print axioms ambientProjection_localFormula
#print axioms trace_comp_ambientProjection
#print axioms physicalCurvature_ambientUnit_trace
#print axioms physicalLocalCoefficient_cartan_eq_trace_on_neighborhood
end KnotHolonomy.ContractRevision20261029.ActualAmbientReducedCurvatureTrace
end
