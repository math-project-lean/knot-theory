import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeHodgeConjugation

/-! Zero preservation of the literal original Hodge formula. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem nativeHodgeAt_zero (q : ASDGeometry.Complement G) :
    ASDGeometry.hodgeAt G g q
      (0 : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hz (w : Fin 2 → TangentSpace (𝓡 4) q) :
      (0 : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) w = (0 : F) := rfl
  simp only [ASDGeometry.hodgeAt, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smulRight_apply, ASDGeometry.raisedCoefficient,
    hz, smul_zero, Finset.sum_const_zero]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
