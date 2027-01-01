import KnotHolonomy.ContractRevision20261029.ActualSelfDualMetricDualJet
import KnotHolonomy.ContractRevision20261029.ActualNormalCoulombCoefficients

/-! Pointwise dual tests for the SAME four normal Coulomb rows. The scalar
test has the original negative trace sign, the other three are the actual
metric-dual wedges projected by the original half-Hodge map. The frozen
normal frame need not be orthonormal away from its freezing point. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalDualRowTests
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029.ActualSelfDualMetricDualPairing
open KnotHolonomy.ContractRevision20261029.ActualSelfDualMetricDualJet
open KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalFourRowDictionary
open KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalSelfDualRows
open KnotHolonomy.ContractRevision20261029.ActualNormalCoulombCoefficients

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

def actualNormalRowScalarTest (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (r : Fin 4) (psi : AdjointModel) : Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z) :=
  Fin.cases (-((S.atlas.charts s).fiberIsometry z).symm psi) (fun _ => 0) r

def actualNormalRowTwoTest (s : Completion.Surface disk) (z0 : Model 4)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (r : Fin 4) (psi : AdjointModel) :
    TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z) :=
  Fin.cases 0 (fun k => actualSelfDualMetricDualWedge S.completion S.metricData.metric
    (coverPoint nu (S.atlas.charts s).chart z)
    (normalFrozenPhysicalFrame S s z0 z (ASDGeometry.pairFirst (fourRowLowIndex k)))
    (normalFrozenPhysicalFrame S s z0 z (ASDGeometry.pairSecond (fourRowLowIndex k)))
    (((S.atlas.charts s).fiberIsometry z).symm psi)) r

theorem actualNormalRowTwoTest_isSelfDual (s : Completion.Surface disk) (z0 : Model 4)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (r : Fin 4) (psi : AdjointModel) :
    ASDGeometry.hodgeAt S.completion S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z)
      (actualNormalRowTwoTest S s z0 z r psi) = actualNormalRowTwoTest S s z0 z r psi := by
  refine Fin.cases ?_ (fun k => ?_) r
  · simp only [actualNormalRowTwoTest,Fin.cases_zero,nativeHodgeAt_zero]
  · exact actualSelfDualMetricDualWedge_isSelfDual _ _ _ _ _ _

/-- The actual rank-two tensor and exact original normal readout are
equal under the four row tests, including all original factors/signs. -/
theorem actualNormalRowTest_jet_pairing
    (hS : S.GeometryConditions) (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : CovariantTensor S.bundle 2)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (r : Fin 4) (psi : AdjointModel) :
    let q := coverPoint nu (S.atlas.charts s).chart z
    let e := metricFrame S.metricData.metric q
    inner ℝ (∑ i : Fin 4, T q ![e i,e i]) (actualNormalRowScalarTest S s z r psi) +
      2 * (∑ i : Fin 4, ∑ j : Fin 4, inner ℝ (T q ![e i,e j])
        (actualNormalRowTwoTest S s z0 z r psi ![e i,e j])) =
      inner ℝ (actualCoulombTargetSign r •
        normalFourJetReadout S s z0 z.val (normalFrozenTensorArray S s z0 T z.val) r) psi := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let q := coverPoint nu (S.atlas.charts s).chart z
  let e := metricFrame S.metricData.metric q
  let I := (S.atlas.charts s).fiberIsometry z
  have hI (a : Fiber S.bundle q) : inner ℝ a (I.symm psi) = inner ℝ (I a) psi := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using (I.inner_map_map a (I.symm psi)).symm
  dsimp only
  rw [actualPhysicalFourRows_normal_frozen S hS s z0 hz0 T z]
  refine Fin.cases ?_ (fun k => ?_) r
  · simp only [actualNormalRowScalarTest,actualNormalRowTwoTest,Fin.cases_zero,
      ContinuousAlternatingMap.coe_zero,Pi.zero_apply,inner_zero_right,Finset.sum_const_zero,mul_zero,add_zero,
      inner_neg_right,actualCoulombTargetSign,ite_true,neg_one_smul,inner_neg_left]
    exact congrArg Neg.neg (hI _)
  · simp only [actualNormalRowScalarTest,actualNormalRowTwoTest,Fin.cases_succ,
      inner_zero_right,zero_add,actualCoulombTargetSign,Fin.succ_ne_zero,ite_false,one_smul]
    rw [actualPhysicalJet_metricDualWedge_pairing S T]
    exact hI _

def actualNormalSourceFourRows (s : Completion.Surface disk) (z0 : Model 4)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (b : Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z))
    (B : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z)) : Fin 4 → AdjointModel :=
  Fin.cases (-((S.atlas.charts s).fiberIsometry z b)) (fun k =>
    (S.atlas.charts s).fiberIsometry z
      ((2 : ℝ) • B ![normalFrozenPhysicalFrame S s z0 z (ASDGeometry.pairFirst (fourRowLowIndex k)),
        normalFrozenPhysicalFrame S s z0 z (ASDGeometry.pairSecond (fourRowLowIndex k))]))

/-- The full scalar and selfdual source is retained. In particular the
scalar source has not been assumed zero or encoded as a one-form. -/
theorem actualNormalRowTest_source_pairing (s : Completion.Surface disk) (z0 : Model 4)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (b : Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z))
    (B : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z))
    (hB : ASDGeometry.hodgeAt S.completion S.metricData.metric
      (coverPoint nu (S.atlas.charts s).chart z) B = B)
    (r : Fin 4) (psi : AdjointModel) :
    inner ℝ b (actualNormalRowScalarTest S s z r psi) +
      orderedTwoPairing B (actualNormalRowTwoTest S s z0 z r psi)
        (metricFrame S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z)) =
      inner ℝ (actualNormalSourceFourRows S s z0 z b B r) psi := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let I := (S.atlas.charts s).fiberIsometry z
  have hI (a : Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z)) :
      inner ℝ a (I.symm psi) = inner ℝ (I a) psi := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using (I.inner_map_map a (I.symm psi)).symm
  refine Fin.cases ?_ (fun k => ?_) r
  · simp only [actualNormalRowScalarTest,actualNormalRowTwoTest,actualNormalSourceFourRows,
      Fin.cases_zero,orderedTwoPairing,ContinuousAlternatingMap.coe_zero,Pi.zero_apply,inner_zero_right,
      Finset.sum_const_zero,add_zero,inner_neg_right,inner_neg_left]
    exact congrArg Neg.neg (hI b)
  · simp only [actualNormalRowScalarTest,actualNormalRowTwoTest,actualNormalSourceFourRows,
      Fin.cases_succ,inner_zero_right,zero_add]
    rw [actualSelfDualMetricDualWedge_pairing S.completion S.metricData.metric _ B hB]
    rw [← real_inner_smul_left]
    exact hI _

#print axioms actualNormalRowTwoTest_isSelfDual
#print axioms actualNormalRowTest_jet_pairing
#print axioms actualNormalRowTest_source_pairing
end KnotHolonomy.ContractRevision20261029.ActualNormalDualRowTests
end
