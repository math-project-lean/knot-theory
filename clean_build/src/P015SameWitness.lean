import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG08

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option linter.defProp false
open Set Function Topology MeasureTheory
open scoped ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapComplement
open SourceActualCapAttachment SourceActualIncomingMetricWindows001 SourceActualIncomingPhysicalMeasure001
open SourceActualTwoCapMetricPieces001 SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261111 SourceActualTwoCapMetricMeasure013
open SourceActualTwoCapDirectFiniteMeasure001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)

local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
local instance (G : Completion.Geometry d.disk) : TopologicalSpace
    (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
/-- One dependent tuple of the literal original C0 choice.  Using the existing
PSigma carrier avoids auxiliary structure recursion through the cap carrier. -/
def GG41OriginalSelection :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  Σ' (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
    (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (V : TopologicalSpace.Opens ClosedBall4) (gamma : ℝ)
    (gX : SmoothMetric (n := 4) (ActualTwoCapComplement x d S.completion))
    (mu : Measure (ActualTwoCapAttachment x d S.completion))
    (D : GG07Data x d n S hn) (_metric : GG08Data x d n S hn g D),
    (∀ p : Completion.Surface d.disk,
      0 < n ∧ (n:ℝ)*(x.omega:ℝ) = ((S.atlas.charts p).ell:ℝ)) ∧
    ActualOutgoingPhysicalTuple x d n S hn anchor g sigma nu W V ∧
    0 < gamma ∧ gamma < capAttachmentWidth x d ∧ gamma ≤ incomingMetricUniformWidth x d ∧
    ActualSameCapMetricRestrictions x d n S hn g gamma gX ∧
    mu = actualDirectPhysicalMeasure x d S gamma nu (incomingActualPhysicalMeasure x d S hn) ∧
    IsFiniteMeasure mu ∧ mu (actualTwoCapDivisor x d S.completion) = 0 ∧
    Measure.IsOpenPosMeasure mu ∧ GG05Data x d n S hn g gamma ∧ D.charts.beta = gamma ∧
    GG02Data x d n hn S g gamma ∧ GG03Data x d n S hn g gamma ∧ GG04BData x d n S hn g gamma

namespace GG41OriginalSelection
variable {x d n S hn anchor} (B : GG41OriginalSelection x d n S hn anchor)
def g := B.1
def sigma := B.2.1
def nu := B.2.2.1
def W := B.2.2.2.1
def V := B.2.2.2.2.1
def gamma := B.2.2.2.2.2.1
def gX := B.2.2.2.2.2.2.1
def mu := B.2.2.2.2.2.2.2.1
def D := B.2.2.2.2.2.2.2.2.1
def metric := B.2.2.2.2.2.2.2.2.2.1
def certificate := B.2.2.2.2.2.2.2.2.2.2
def integrality := B.certificate.1
def physical := B.certificate.2.1
def gamma_pos := B.certificate.2.2.1
def gamma_lt_width := B.certificate.2.2.2.1
def gamma_le_incoming := B.certificate.2.2.2.2.1
def restrictions := B.certificate.2.2.2.2.2.1
def measure_eq := B.certificate.2.2.2.2.2.2.1
def finite := B.certificate.2.2.2.2.2.2.2.1
def divisor_null := B.certificate.2.2.2.2.2.2.2.2.1
def positive := B.certificate.2.2.2.2.2.2.2.2.2.1
def D5 := B.certificate.2.2.2.2.2.2.2.2.2.2.1
def same_beta := B.certificate.2.2.2.2.2.2.2.2.2.2.2.1
def D2 := B.certificate.2.2.2.2.2.2.2.2.2.2.2.2.1
def D3 := B.certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def D4 := B.certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sameD5 : GG05Data x d n S hn B.g B.D.charts.beta := by
  have hb : B.D.charts.beta = B.gamma := B.same_beta
  rw [hb]
  exact B.D5
end GG41OriginalSelection

theorem exists_GG41OriginalSelection
    (hS : S.GeometryConditions) (hInput : SourceEndpointContracts.Task0306.Input)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S) :
    Nonempty (GG41OriginalSelection x d n S hn anchor) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨integ,g,sigma,nu,W,V,gamma,gX,mu,phys,hgamma,hw,hb,res,meas,fin,nul,
    positive,D2,D3,D5,D4,D,same⟩ :=
    exists_GG07Data_original_C0 x d n S hS hn hInput hAb pos anchor
  have res' : ActualSameCapMetricRestrictions x d n S hn g D.charts.beta gX := by
    rw [same]
    exact res
  let D8 := GG08Data.ofSameWitness x d n S hn hS anchor g sigma nu W V phys D gX res'
  exact ⟨⟨g,sigma,nu,W,V,gamma,gX,mu,D,D8,integ,phys,hgamma,hw,hb,res,meas,
    fin,nul,positive,D5,same,D2,D3,D4⟩⟩

/-- Chosen once, before any late reduction input; all data share this value. -/
def GG41OriginalSelection.ofOriginal
    (hS : S.GeometryConditions) (hInput : SourceEndpointContracts.Task0306.Input)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S) :
    GG41OriginalSelection x d n S hn anchor :=
  Classical.choice (exists_GG41OriginalSelection x d n S hn anchor hS hInput hAb pos)

#print axioms exists_GG41OriginalSelection
#print axioms GG41OriginalSelection.sameD5
end KnotHolonomy.ContractRevision20261117.SourceForward0306
