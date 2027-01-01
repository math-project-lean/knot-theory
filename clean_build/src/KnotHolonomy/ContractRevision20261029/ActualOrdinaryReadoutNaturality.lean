import KnotHolonomy.ContractRevision20261029.ActualOrdinaryFourRowReadout

/-! The exact ordinary four-row readout commutes with coefficient linear
maps. In particular its SAME scalar principal matrices act on arbitrary
coefficient vectors, with no new symbol or regularity assumption. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryReadoutNaturality
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryCoulombCoefficients ActualOrdinaryFourRowReadout

variable {K : Representative} {disk : ImmersedDisk K}
  (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
variable {W V : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V]

theorem ordinaryFourJetReadout_map (q : ASDGeometry.Complement G) (z0 z : Model 4)
    (D : Fin 4 → Fin 4 → W) (L : W →ₗ[ℝ] V) (r : Fin 4) :
    ordinaryFourJetReadout G g q z0 z (fun a b => L (D a b)) r =
      L (ordinaryFourJetReadout G g q z0 z D r) := by
  refine Fin.cases ?_ (fun k => ?_) r <;>
    simp only [ordinaryFourJetReadout,Fin.cases_zero,Fin.cases_succ,
      nativeCoefficientMatrixAction,alternatingJetCoefficients,Pi.add_apply,
      map_neg,map_sum,map_smul,map_add,map_sub]

theorem ordinaryFourJetReadout_scalar_vector (q : ASDGeometry.Complement G) (z0 z : Model 4)
    (D : Fin 4 → Fin 4 → ℝ) (v : W) (r : Fin 4) :
    ordinaryFourJetReadout G g q z0 z (fun a b => D a b • v) r =
      ordinaryFourJetReadout G g q z0 z D r • v :=
  ordinaryFourJetReadout_map G g q z0 z D ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v) r

theorem ordinaryFourJetReadout_principal_vector (q : ASDGeometry.Complement G)
    (z0 z : Model 4) (j d r : Fin 4) (v : W) :
    ordinaryFourJetReadout G g q z0 z
      (fun a b => ((if a=d then (1 : ℝ) else 0) * nativeFrozenChartFrameInverse G g q z0 j b) • v) r =
      actualOrdinaryCoulombCoefficient G g q z0 r j d z • v := by
  rw [ordinaryFourJetReadout_scalar_vector,ordinaryFourJetReadout_principal]

theorem ordinaryFourJetReadout_principal_sum (q : ASDGeometry.Complement G)
    (z0 z : Model 4) (D : Fin 4 → Fin 4 → W) (r : Fin 4) :
    ordinaryFourJetReadout G g q z0 z
      (fun a b => ∑ j : Fin 4, nativeFrozenChartFrameInverse G g q z0 j b • D j a) r =
      ∑ j : Fin 4, ∑ d : Fin 4, actualOrdinaryCoulombCoefficient G g q z0 r j d z • D j d := by
  let M (j d : Fin 4) : Fin 4 → Fin 4 → W := fun a b =>
    ((if a=d then (1 : ℝ) else 0) * nativeFrozenChartFrameInverse G g q z0 j b) • D j d
  have he : (fun a b => ∑ j : Fin 4, nativeFrozenChartFrameInverse G g q z0 j b • D j a) =
      ∑ j : Fin 4, ∑ d : Fin 4, M j d := by
    funext a b
    simp only [M,Finset.sum_apply,ite_mul,one_mul,zero_mul,ite_smul,zero_smul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [he]
  change ordinaryFourJetReadoutLinear G g q z0 z r (∑ j : Fin 4, ∑ d : Fin 4, M j d) = _
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro d _
  exact ordinaryFourJetReadout_principal_vector G g q z0 z j d r (D j d)

#print axioms ordinaryFourJetReadout_map
#print axioms ordinaryFourJetReadout_principal_vector
#print axioms ordinaryFourJetReadout_principal_sum
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryReadoutNaturality
end
