import KnotHolonomy.ContractRevision20261029.ActualOrdinaryCoulombCoefficients
import KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout

/-! The full original ordinary trace / doubled-selfdual readout, in one
fixed inverse-Gram target frame. Its actual derivative coefficients are
exactly the already verified ordinary Coulomb principal coefficients. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryFourRowReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualOneFormPrincipalFrame ActualOrdinaryCoulombCoefficients

variable {K : Representative} {disk : ImmersedDisk K}
  (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

def ordinaryFourJetReadout (q : ASDGeometry.Complement G) (z0 z : Model 4)
    (D : Fin 4 → Fin 4 → W) (r : Fin 4) : W :=
  Fin.cases (-(∑ a : Fin 4, ∑ b : Fin 4, (chartMetric g q z)⁻¹ a b • D a b))
    (fun k => nativeCoefficientMatrixAction
      (nativeExteriorTwoMatrix (nativeFrozenChartFrameMatrix G g q z0))
      (alternatingJetCoefficients D +
        nativeCoefficientMatrixAction (nativeChartHodgeCoefficient G g q z)
          (alternatingJetCoefficients D))
      (Fin.castLE (by decide : 3 ≤ 6) k)) r

theorem ordinaryFourJetReadout_add (q : ASDGeometry.Complement G) (z0 z : Model 4)
    (D E : Fin 4 → Fin 4 → W) (r : Fin 4) :
    ordinaryFourJetReadout G g q z0 z (D+E) r =
      ordinaryFourJetReadout G g q z0 z D r + ordinaryFourJetReadout G g q z0 z E r := by
  have ha : alternatingJetCoefficients (D+E) =
      alternatingJetCoefficients D + alternatingJetCoefficients E := by
    funext k
    simp only [alternatingJetCoefficients,Pi.add_apply]
    abel
  unfold ordinaryFourJetReadout
  refine Fin.cases ?_ (fun k => ?_) r
  · simp only [Fin.cases_zero,Pi.add_apply,smul_add,Finset.sum_add_distrib,neg_add]
  · simp only [Fin.cases_succ,ha,nativeCoefficientMatrixAction_map_add,Pi.add_apply]
    abel

theorem ordinaryFourJetReadout_smul (q : ASDGeometry.Complement G) (z0 z : Model 4)
    (c : ℝ) (D : Fin 4 → Fin 4 → W) (r : Fin 4) :
    ordinaryFourJetReadout G g q z0 z (c • D) r = c • ordinaryFourJetReadout G g q z0 z D r := by
  have ha : alternatingJetCoefficients (c • D) = c • alternatingJetCoefficients D := by
    funext k
    simp only [alternatingJetCoefficients,Pi.smul_apply,smul_sub]
  have hm (M : Matrix (Fin 6) (Fin 6) ℝ) (v : Fin 6 → W) :
      nativeCoefficientMatrixAction M (c • v) = c • nativeCoefficientMatrixAction M v := by
    funext k
    simp only [nativeCoefficientMatrixAction,Pi.smul_apply,Finset.smul_sum,smul_comm _ c]
  unfold ordinaryFourJetReadout
  refine Fin.cases ?_ (fun k => ?_) r
  · simp only [Fin.cases_zero,Pi.smul_apply,smul_comm _ c,← Finset.smul_sum,smul_neg]
  · simp only [Fin.cases_succ,ha,hm,← smul_add,Pi.smul_apply]

def ordinaryFourJetReadoutLinear (q : ASDGeometry.Complement G) (z0 z : Model 4) (r : Fin 4) :
    (Fin 4 → Fin 4 → W) →ₗ[ℝ] W where
  toFun D := ordinaryFourJetReadout G g q z0 z D r
  map_add' D E := ordinaryFourJetReadout_add G g q z0 z D E r
  map_smul' c D := ordinaryFourJetReadout_smul G g q z0 z c D r

theorem ordinaryFourJetReadout_principal (q : ASDGeometry.Complement G)
    (z0 z : Model 4) (j d r : Fin 4) :
    ordinaryFourJetReadout G g q z0 z
      (fun a b => (if a=d then (1 : ℝ) else 0) *
        nativeFrozenChartFrameInverse G g q z0 j b) r =
      actualOrdinaryCoulombCoefficient G g q z0 r j d z := by
  have ha : alternatingJetCoefficients
      (fun a b => (if a=d then (1 : ℝ) else 0) *
        nativeFrozenChartFrameInverse G g q z0 j b) =
      actualOneFormPrincipalExterior (nativeFrozenChartFrameInverse G g q z0) j d := rfl
  unfold ordinaryFourJetReadout actualOrdinaryCoulombCoefficient
  refine Fin.cases ?_ (fun k => ?_) r
  · simp only [Fin.cases_zero,smul_eq_mul,mul_ite,mul_one,one_mul,mul_zero,
      ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  · simp only [Fin.cases_succ,ha]

#print axioms ordinaryFourJetReadout_add
#print axioms ordinaryFourJetReadout_smul
#print axioms ordinaryFourJetReadout_principal
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryFourRowReadout
end

