import P053NormalizedChartDensity
import P053DeckPhysicalAdjoint

/-! Physical I06 adjointness with the exact one chart-order half-density. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set
open scoped ContDiff Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets P038Geometry
namespace P053.NormalizedSourcePairing
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  (g : NativeMetricData A) (B : NativeAdjointData A V)

def source (i : A.Chart) (z : A.Model) :
    NativeOrdered A.dimension 1 (V i) →L[ℝ] NativeE (A.dimension*3) :=
  NormalizedChartDensity.half g i z • (actualSourceFrame g B i z).toContinuousLinearMap

def sourceInverse (i : A.Chart) (z : A.Model) :
    NativeE (A.dimension*3) →L[ℝ] NativeOrdered A.dimension 1 (V i) :=
  NormalizedChartDensity.inverseHalf g i z • (actualSourceFrame g B i z).symm.toContinuousLinearMap

theorem density_inverse_pairing (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
    (T : NativeOrdered A.dimension 1 (V i)) (w : NativeE (A.dimension*3)) :
    NormalizedChartDensity.density g i z *
      DeckPhysicalPairing.orderedPairingCLM A V g i z 1 T (sourceInverse g B i z w) =
      inner ℝ (source g B i z T) w := by
  rw [DeckPhysicalPairing.orderedPairingCLM_eq A V g i z 1 hz,
    ← actualSourceFrame_intrinsic_pairing g B i z hz]
  change _ * inner ℝ (actualSourceFrame g B i z T)
    (actualSourceFrame g B i z
      (NormalizedChartDensity.inverseHalf g i z • (actualSourceFrame g B i z).symm w)) =
      inner ℝ (NormalizedChartDensity.half g i z • actualSourceFrame g B i z T) w
  rw [map_smul,ContinuousLinearEquiv.apply_symm_apply,real_inner_smul_right,real_inner_smul_left,
    ← NormalizedChartDensity.half_square g i z hz]
  rw [pow_two,mul_assoc,← mul_assoc (NormalizedChartDensity.half g i z)
    (NormalizedChartDensity.inverseHalf g i z),NormalizedChartDensity.half_mul_inverse g i z hz]
  ring

#print axioms density_inverse_pairing
end P053.NormalizedSourcePairing
