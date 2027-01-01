import GeometryTargetMetric

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "B" => (P).D28.native

/-- Full actual genuine-target pairing in the smooth oriented frame. -/
theorem originalExterior_pairing_six_smoothFrame (i : (A).Chart) (z : (A).domain i)
    (p q : NativeChartLocalization.genuineTargetFibre H Q.D8.metric B i z) :
    inner ℝ p q = inner ℝ p.1 q.1 + ∑ k : Fin 6,
      inner ℝ
        (actualTwoFormFrameCoefficient p.2.val (actualTangentBasis Q.D8.metric i z) k)
        (actualTwoFormFrameCoefficient q.2.val (actualTangentBasis Q.D8.metric i z) k) := by
  have hp := originalExterior_norm_six_smoothFrame x d n S hS hAb pos anchor hn Q hReduction i z p
  have hq := originalExterior_norm_six_smoothFrame x d n S hS hAb pos anchor hn Q hReduction i z q
  have hpq := originalExterior_norm_six_smoothFrame x d n S hS hAb pos anchor hn Q hReduction i z (p+q)
  have hscalar : (p+q).1 = p.1+q.1 := rfl
  have hsum (k : Fin 6) :
      actualTwoFormFrameCoefficient (p+q).2.val (actualTangentBasis Q.D8.metric i z) k =
        actualTwoFormFrameCoefficient p.2.val (actualTangentBasis Q.D8.metric i z) k +
        actualTwoFormFrameCoefficient q.2.val (actualTangentBasis Q.D8.metric i z) k := rfl
  rw [hscalar,norm_add_sq_real,norm_add_sq_real] at hpq
  simp_rw [hsum,norm_add_sq_real] at hpq
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hpq
  linarith

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
