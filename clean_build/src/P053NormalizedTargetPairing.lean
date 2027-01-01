import P053GenuineTargetPairing
import P053NormalizedChartDensity

/-! Exact inverse I06 pairing on the genuine scalar/self-dual fibre.
The original one-half exterior metric and one chart-order density are
both retained by the original genuine metric isometry. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000
open Set
open scoped Topology InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P053.NormalizedTargetPairing
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (V : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (g : NativeMetricData A) (H : NativeHodgeTwoData A V)
  (i : A.Chart) (z : A.domain i) {r : ℕ}
  (e : GenuineTargetPairing.Fibre A V B g H i z ≃ₗᵢ[ℝ] NativeE r)

 theorem density_inverse_pairing (p : GenuineTargetPairing.Fibre A V B g H i z)
    (w : NativeE r) :
    NormalizedChartDensity.density g i z *
      DeckPhysicalPairing.genuineTargetPairingCLM A V g i z
        (GenuineTargetPairing.read A V B g H i z p)
        (GenuineTargetPairing.read A V B g H i z
          (NormalizedChartDensity.inverseHalf g i z • e.symm w)) =
      inner ℝ (NormalizedChartDensity.half g i z • e p) w := by
  rw [GenuineTargetPairing.pairing,real_inner_smul_right,real_inner_smul_left]
  have he := e.inner_map_map p (e.symm w)
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  rw [← he,← NormalizedChartDensity.half_square g i z z.property]
  rw [pow_two,mul_assoc,← mul_assoc (NormalizedChartDensity.half g i z)
    (NormalizedChartDensity.inverseHalf g i z),
    NormalizedChartDensity.half_mul_inverse g i z z.property]
  ring

#print axioms density_inverse_pairing
end P053.NormalizedTargetPairing
