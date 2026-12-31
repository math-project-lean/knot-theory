import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeExteriorLocalOperator
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.SpatialPhysicalSchwartzGraph
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.SpatialVariableGraphLift

/-!
# Actual local first regularity and compactness of the native exterior graph

The small principal coefficients are constructed from the original native
frame.  Their compact-core equations are the actual original Hessian
equations proved in `NativeExteriorLocalOperator`.  Closed range and dense
original compact graphs then construct the genuine bounded H¹ realization.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff SchwartzMap InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open SphereIntegration GaugeGeometry ManifoldConnections
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm SpatialHessian
open FixedConeBridge EuclideanDirac KnotHolonomy.Analysis.SU2AngularConnection

section Local
variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (p₀ : Complement K) (chi eta : 𝓢(Spatial,ℝ))
  (hchi : ∀ x ∈ tsupport eta, (chi : Spatial → ℝ) =ᶠ[𝓝 x] (fun _ => 1))
  (hbase : ∀ x ∈ tsupport eta,
    (fun y => nativeExteriorOperatorPlateau K z₀ hR hRt
      (nativeFrozenSpatialChange K hnu.ne' z₀ p₀ y)) =ᶠ[𝓝 x] (fun _ => 1))

include hchi hbase in
/-- The H¹ witness on every original compact graph is the genuine
physical Schwartz embedding, with its two graph coordinates identified. -/
theorem nativeExteriorH1CoreWitness (u : compactSmoothCore K nu z₀) :
    ∃ w : SpatialH1,
      EuclideanDerivatives.value w = complexifyRealL2
        (nativeExteriorGraphValue K hnu z₀ hR hRt A hA hreg p₀ eta
          (nativeCompactCoreToGraph K hnu z₀ A hA hreg u)) ∧
      variableH1Operator
        (fun j => (complexifiedSchwartzCoefficient
          (nativeExteriorLocalizedPrincipal K hnu.ne' z₀ hR hRt p₀ chi j)).toBoundedContinuousFunction)
        (complexifiedSchwartzCoefficient 0).toBoundedContinuousFunction w = complexifyRealL2
          (nativeExteriorGraphOutput K hnu z₀ hR hRt A hA hreg p₀ eta
            (nativeCompactCoreToGraph K hnu z₀ A hA hreg u)) := by
  let f := nativeExteriorLocalizedSchwartz K hnu.ne' z₀ p₀ eta u
  refine ⟨spatialPhysicalSchwartzLift f, ?_, ?_⟩
  · have hs : ∀ x ∈ tsupport eta, nativeFrozenSpatialChange K hnu.ne' z₀ p₀ x ∈
        tsupport (nativeExteriorOperatorPlateau K z₀ hR hRt) := by
      intro x hx
      apply subset_tsupport _
      change nativeExteriorOperatorPlateau K z₀ hR hRt
        (nativeFrozenSpatialChange K hnu.ne' z₀ p₀ x) ≠ 0
      rw [(hbase x hx).eq_of_nhds]
      exact one_ne_zero
    rw [nativeExteriorGraphValue_core K hnu z₀ hR hRt A hA hreg p₀ eta hs u]
    exact spatialPhysicalSchwartzLift_value f
  · rw [spatialPhysicalSchwartzLift_variable]
    exact congrArg complexifyRealL2
      (nativeExteriorGraphOutput_core K hnu z₀ hR hRt A hA hreg p₀ chi eta hchi hbase u)

variable (hsmall : principalSize (fun j => (complexifiedSchwartzCoefficient
  (nativeExteriorLocalizedPrincipal K hnu.ne' z₀ hR hRt p₀ chi j)).toBoundedContinuousFunction) < 1)

/-- The actual bounded H¹ map of the original native minimal graph on the
constructed local exterior chart. -/
def nativeExteriorLocalH1 : NativeGraphDomain K hnu z₀ A hA hreg →L[ℝ] SpatialH1 :=
  spatialVariableGraphLift
    (fun j => (complexifiedSchwartzCoefficient
      (nativeExteriorLocalizedPrincipal K hnu.ne' z₀ hR hRt p₀ chi j)).toBoundedContinuousFunction)
    (complexifiedSchwartzCoefficient 0).toBoundedContinuousFunction hsmall
    (nativeExteriorGraphValue K hnu z₀ hR hRt A hA hreg p₀ eta)
    (nativeExteriorGraphOutput K hnu z₀ hR hRt A hA hreg p₀ eta)
    (nativeCompactCoreToGraph K hnu z₀ A hA hreg)
    (nativeCompactCoreToGraph_denseRange K hnu z₀ A hA hreg)
    (nativeExteriorH1CoreWitness K hnu z₀ hR hRt A hA hreg p₀ chi eta hchi hbase)

theorem nativeExteriorLocalH1_value :
    ((EuclideanDerivatives.value (E := Spatial) (F := ComplexForm)).restrictScalars ℝ).comp
      (nativeExteriorLocalH1 K hnu z₀ hR hRt A hA hreg p₀ chi eta hchi hbase hsmall) =
      complexifyRealL2.comp (nativeExteriorGraphValue K hnu z₀ hR hRt A hA hreg p₀ eta) :=
  spatialVariableGraphLift_value _ _ hsmall _ _ _
    (nativeCompactCoreToGraph_denseRange K hnu z₀ A hA hreg)
    (nativeExteriorH1CoreWitness K hnu z₀ hR hRt A hA hreg p₀ chi eta hchi hbase)

include hchi hbase hsmall in
theorem nativeExterior_local_compact (heta : HasCompactSupport (eta : Spatial → ℝ)) :
    IsCompactOperator (nativeExteriorGraphValue K hnu z₀ hR hRt A hA hreg p₀ eta) := by
  apply spatialRealCompact_of_small_principal_core
    (fun j => (complexifiedSchwartzCoefficient
      (nativeExteriorLocalizedPrincipal K hnu.ne' z₀ hR hRt p₀ chi j)).toBoundedContinuousFunction)
    (complexifiedSchwartzCoefficient 0).toBoundedContinuousFunction hsmall
    (nativeExteriorGraphValue K hnu z₀ hR hRt A hA hreg p₀ eta)
    (nativeExteriorGraphOutput K hnu z₀ hR hRt A hA hreg p₀ eta)
    (nativeCompactCoreToGraph K hnu z₀ A hA hreg)
    (nativeCompactCoreToGraph_denseRange K hnu z₀ A hA hreg)
    (nativeExteriorH1CoreWitness K hnu z₀ hR hRt A hA hreg p₀ chi eta hchi hbase)
    (tsupport eta) heta
  intro u
  let e := nativeFrozenSpatialChange K hnu.ne' z₀ p₀
  let U := nativeExteriorForwardL2 K hnu.ne' z₀
    (nativeExteriorOuterRadius_pos K z₀ hR hRt)
    (nativeExteriorOuterRadius_le_tube K z₀ hR hRt) (nativeGraphValue K hnu z₀ A hA hreg u)
  filter_upwards [spatialRealScalarProduct_ae eta (spatialLinearPullback e U)] with x hx
  intro hs
  change (spatialRealScalarProduct eta (spatialLinearPullback e U)) x = 0
  rw [hx, image_eq_zero_of_notMem_tsupport hs, zero_smul]

end Local

/-- At every actual exterior point, the geometry supplies a genuine local
plateau whose actual native graph localization is compact.  All analytic
inputs are proved above; only the original geometry and smooth connection
are parameters. -/
theorem nativeExterior_local_compact_exists (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (p₀ : Complement K) (hp₀ : p₀ ∉ complementTubeBall K R) :
    ∃ eta : 𝓢(Spatial,ℝ), HasCompactSupport (eta : Spatial → ℝ) ∧
      (eta : Spatial → ℝ) =ᶠ[𝓝 (nativeFrozenSpatialCenter K hnu.ne' z₀ p₀)] (fun _ => 1) ∧
      IsCompactOperator ((nativeExteriorLocalizedValue K hnu z₀ hR hRt p₀ eta).comp
        (nativeGraphValue K hnu z₀ A hA hreg)) := by
  obtain ⟨chi, eta, _, heta, hgerm, _, hchi, hbase, hsmall⟩ :=
    nativeExterior_small_principal_nested_cutoffs_exists K hnu.ne' z₀ hR hRt p₀ hp₀
  exact ⟨eta, heta, hgerm,
    nativeExterior_local_compact K hnu z₀ hR hRt A hA hreg p₀ chi eta hchi hbase hsmall heta⟩

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
