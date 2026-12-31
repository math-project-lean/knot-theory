import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineTangentReturn

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

/-- The actual affine ordinary-chart inverse returns its original coordinate.
The fixed anchor and normalization map are retained literally. -/
theorem actual_affine_chart_inverse_has_its_same_coordinate
    (a : M) (L : V ≃L[ℝ] V) (x : V)
    (hx : extChartAt 𝓘(ℝ,V) a a + L x ∈ (extChartAt 𝓘(ℝ,V) a).target) :
    L.symm (extChartAt 𝓘(ℝ,V) a
      ((extChartAt 𝓘(ℝ,V) a).symm (extChartAt 𝓘(ℝ,V) a a + L x)) -
      extChartAt 𝓘(ℝ,V) a a) = x := by
  rw [(extChartAt 𝓘(ℝ,V) a).right_inv hx, add_sub_cancel_left,
    L.symm_apply_apply]

/-- Reading the genuine derivative of the affine ordinary inverse chart in
the same anchored tangent trivialization gives the exact normalization map.
This is a statement about the actual tangent bundle, not a scalar replacement. -/
theorem actual_affine_chart_tangent_has_its_same_anchored_read
    (a : M) (L : V ≃L[ℝ] V) (x : V)
    (hx : extChartAt 𝓘(ℝ,V) a a + L x ∈ (extChartAt 𝓘(ℝ,V) a).target)
    (v : V) :
    (trivializationAt V (TangentSpace 𝓘(ℝ,V)) a).continuousLinearMapAt ℝ
      ((extChartAt 𝓘(ℝ,V) a).symm (extChartAt 𝓘(ℝ,V) a a + L x))
      (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V)
        (fun z : V => (extChartAt 𝓘(ℝ,V) a).symm (extChartAt 𝓘(ℝ,V) a a + L z)) x v) =
    L v := by
  let c := extChartAt 𝓘(ℝ,V) a
  let aff : V → V := fun z => c a + L z
  have hAff : HasMFDerivAt 𝓘(ℝ,V) 𝓘(ℝ,V) aff x L.toContinuousLinearMap :=
    (L.toContinuousLinearMap.hasFDerivAt.const_add (c a)).hasMFDerivAt
  have hInv : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) c.symm (aff x) := by
    simpa only [c, aff, mfld_simps, mdifferentiableWithinAt_univ] using
      (mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ,V)) hx)
  have hq : c.symm (aff x) ∈ (chartAt V a).source := by
    simpa only [c, aff, extChartAt_source] using c.map_target hx
  have hCancel :
      (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) c (c.symm (aff x))).comp
        (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) c.symm (aff x)) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ,V) (aff x)) := by
    simpa only [c, aff, mfld_simps, mfderivWithin_univ] using
      (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ,V)) hx)
  have hChain := mfderiv_comp x hInv hAff.mdifferentiableAt
  change (trivializationAt V (TangentSpace 𝓘(ℝ,V)) a).continuousLinearMapAt ℝ
    (c.symm (aff x)) (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) (c.symm ∘ aff) x v) = L v
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hq, hChain, hAff.mfderiv]
  change ((mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) c (c.symm (aff x))).comp
    ((mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) c.symm (aff x)).comp L.toContinuousLinearMap)) v = L v
  rw [← ContinuousLinearMap.comp_assoc, hCancel]
  rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineTangentReturn
