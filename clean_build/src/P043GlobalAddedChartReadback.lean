import P043GlobalAddedChartReadbackBase
import P043GlobalLocalEnergyTools


noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
open Set Function Filter Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalAddedChartEnergy
open Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction P026Connection
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043NativeMultiplierEnergy NativeFiniteJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
attribute [local instance] globalAddedReadbackTopology
attribute [local instance] globalAddedReadbackT2Space
attribute [local instance] globalAddedReadbackCompactSpace
local notation "J" => Normalized809Index x d n S
local notation "D0" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "D28" j => P043GlobalAddedChartData.D28 x d n S hn anchor w hS hAb pos hR j
local notation "D31" j => P043GlobalAddedChartData.D31 x d n S hn anchor w hS hAb pos hR j
local notation "D29" j => P043GlobalAddedChartData.D29 x d n S hn anchor w hS hAb pos hR j
local notation "F0" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "FA" j => selectedFibre x d n S hS hAb anchor hn (D7 j)
local notation "C0" => D01NativeCore.originalCoefficients w.Q.D7.native w.Q.D8.metric F0
  (selectedCoefficients x d S hS hAb anchor hn w.Q.D7)
local notation "CA" j => D01NativeCore.originalCoefficients (D7 j).native (D8 j).metric (FA j)
  (selectedCoefficients x d S hS hAb anchor hn (D7 j))
variable (r : ℕ) (s : (Normalized809Index x d n S)→E4→NativeOrdered 4 r AdjointModel)
  (hsm : ∀i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hcov : ∀{i j}(A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j) z,
    z∈A.base.source→∀v:Fin r→E4,s j (A.base z) (fun k=>fderiv ℝ A.base z (v k))=((P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)).E A z (s i z v))

/-! Exact field identification for the unchanged selected core and the
one-chart auxiliary core. These equalities allow estimates for local
physical tensors without introducing an uncut global tensor core. -/


/-- Recover the field value on the actual ordered core before comparing its coordinates. -/
def added_core_value (j : J) (z : E4)
    (hz : z∈(D7 j).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1))) (v : Fin r→E4) :=
  let i := (0 : Fin (w.Q.D7.charts.finite.size + 1))
  let h := P043RotationSelectedTensorCore.core_value x d n S hS hAb anchor hn
    (D7 j) (D28 j) (D29 j) r s hsm hcov univ isCompact_univ
    (fun _ _ _ hp=>False.elim (hp (mem_univ _))) i z
  let he := congrArg (fun T : NativeOrdered 4 r ((FA j) i) =>
    selectedCoordinates x d n S hS hAb anchor hn (D7 j) i (T v)) h
  he.trans (added_value x d n S hn anchor w hS hAb r s j z hz v)

def added_energy_of_local (j : J) (a : ℕ)
    (t : E4→NativeOrdered 4 r ((FA j) (0 : Fin (w.Q.D7.charts.finite.size + 1)))) (U : Set E4)
    (hU : IsOpen U) (hUi : U⊆(D7 j).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    (hread : ∀z∈U,∀v : Fin r→E4,
      selectedCoordinates x d n S hS hAb anchor hn (D7 j) (0 : Fin (w.Q.D7.charts.finite.size + 1)) (t z v)=s j z v)
    (z : E4) (hz : z∈U) :=
  (nativeJetEnergy_eq_jetEnergy (R := (D29 j).tensor.ordered r)
    (CA j) (D8 j).metric
    (addedCore x d n S hn anchor w hS hAb pos hR r s hsm hcov j)
    a (0 : Fin (w.Q.D7.charts.finite.size + 1)) z).trans
    (P043GlobalLocalEnergyTools.energy_congrOn
      ((CA j).christoffel (0 : Fin (w.Q.D7.charts.finite.size + 1)))
      ((CA j).coefficient (0 : Fin (w.Q.D7.charts.finite.size + 1)))
      ((addedCore x d n S hn anchor w hS hAb pos hR r s hsm hcov j).val
        (0 : Fin (w.Q.D7.charts.finite.size + 1))) t hU
      (by
        intro y hy
        apply ContinuousMultilinearMap.ext
        intro v
        exact Equiv.injective
          (selectedCoordinates x d n S hS hAb anchor hn (D7 j)
            (0 : Fin (w.Q.D7.charts.finite.size + 1))).toEquiv
          ((added_core_value x d n S hn anchor w hS hAb pos hR r s hsm hcov j y
            (hUi hy) v).trans (hread y hy v).symm))
      a (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric
        (0 : Fin (w.Q.D7.charts.finite.size + 1)) z) z hz)

#print axioms baseCore_eq
#print axioms added_energy_of_local
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalAddedChartEnergy
