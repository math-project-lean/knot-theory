import P023LocalIntegrationFaces
import P023LocalIntegrationZero

/-! Original SC22 analytic proof transported to a half-space manifold.
This localizes the input form; the coefficient integral and signed faces are unchanged. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
open Set Function Filter Manifold Convexity CategoryTheory MeasureTheory
open scoped ContDiff Manifold Simplicial Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023LocalIntegration
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SC22R1 SC22 SC20Actual

section OriginalProof0

open SC20Actual SC22R1
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂4) ∞ M]

abbrev actualSmoothSingular : SSet.{0} := (smoothSingularSubcomplex (Y := M) (𝓡∂4)).toSSet

/-- Integration on the literal original admissible generators, extended to
the original rational chain object with complex values. -/
def absoluteIntegration (k : ℕ) (omega : SC01.NativeSmooth (M := M) (𝓡∂4) k) :
    Cochain (actualSmoothSingular M) k :=
  cochainOfValues (actualSmoothSingular M) k
    (fun s => simplexIntegral M k s.val s.property omega)

theorem absoluteIntegration_generator (k : ℕ) (omega : SC01.NativeSmooth (M := M) (𝓡∂4) k)
    (s : (actualSmoothSingular M) _⦋k⦌) :
    (absoluteIntegration M k omega).hom
      (((actualSmoothSingular M).ιChainComplex (R := rationalCoeff) s).hom
        (ULift.up (1 : ℚ))) = simplexIntegral M k s.val s.property omega :=
  cochainOfValues_generator _ _ _ _

/-- The alternating face differential is exactly the one in SC20. -/
theorem absoluteIntegration_stokes (k : ℕ) (omega : SC01.NativeSmooth (M := M) (𝓡∂4) k) :
    cochainD (actualSmoothSingular M) k (absoluteIntegration M k omega) =
      absoluteIntegration M (k+1) (SC01.nativeD (M := M) (𝓡∂4) k omega) := by
  apply cochainOfValues_d
  intro s
  exact simplexIntegral_stokes M k s.val s.property omega

theorem absoluteIntegration_add (k : ℕ) (omega eta : SC01.NativeSmooth (M := M) (𝓡∂4) k) :
    absoluteIntegration M k (omega+eta) =
      absoluteIntegration M k omega + absoluteIntegration M k eta := by
  apply SSet.chainComplex_hom_ext
  intro s
  simp only [absoluteIntegration, Preadditive.comp_add, ι_cochainOfValues]
  ext q
  change q.down • simplexIntegral M k s.val s.property (omega+eta) =
    q.down • simplexIntegral M k s.val s.property omega +
      q.down • simplexIntegral M k s.val s.property eta
  rw [simplexIntegral_add, smul_add]

theorem absoluteIntegration_zero (k : ℕ) : absoluteIntegration M k 0 = 0 := by
  have h := absoluteIntegration_add M k 0 0
  simpa using (add_left_cancel (show absoluteIntegration M k 0 + 0 =
    absoluteIntegration M k 0 + absoluteIntegration M k 0 by simpa using h)).symm

#print axioms absoluteIntegration
#print axioms absoluteIntegration_stokes
#print axioms absoluteIntegration_generator

theorem absoluteIntegration_rat_smul (k : ℕ) (r : ℚ)
    (omega : SC01.NativeSmooth (M := M) (𝓡∂4) k) :
    absoluteIntegration M k (r • omega) = r • absoluteIntegration M k omega := by
  apply SSet.chainComplex_hom_ext
  intro s
  simp only [absoluteIntegration, Linear.comp_smul, ι_cochainOfValues]
  ext q
  change q.down • simplexIntegral M k s.val s.property (r • omega) =
    r • (q.down • simplexIntegral M k s.val s.property omega)
  rw [← IsScalarTower.algebraMap_smul ℂ r omega, simplexIntegral_smul,
    IsScalarTower.algebraMap_smul]
  exact smul_comm _ _ _

/-- The local form-to-cochain map keeps original rational chains and complex values. -/
def absoluteIntegrationLinear (k : ℕ) :
    SC01.NativeSmooth (M := M) (𝓡∂4) k →ₗ[ℚ] Cochain (actualSmoothSingular M) k where
  toFun := absoluteIntegration M k
  map_add' := absoluteIntegration_add M k
  map_smul' := absoluteIntegration_rat_smul M k

#print axioms absoluteIntegrationLinear

end OriginalProof0

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023LocalIntegration
