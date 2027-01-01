import D01NativeCoreDifferential
import P026OriginalSameTuple
import GG39bOriginalCorePartition
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02GlobalExteriorCompletionConsumer
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02GlobalPhysicalPartitionReadback

/-! The actual full two-cap theta source norm uses the existing I02 global
physical integral and the I03 computed quotient/completion. Its primitive
first-jet covariance is derived from the already constructed original GG31
operator. No completed-domain injectivity is a field or premise here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.D01Theta
open NativeFiniteJets NativeSobolevCompletion D01NativeCore
universe u v
section ArrowLaw
variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable (A : NativeAtlasData M) (g : NativeMetricData A)
variable (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
variable (B : NativeAdjointData A V)
variable (C : ∀ i, A.Model → A.Model →L[ℝ] V i →L[ℝ] V i)
variable (D : NativeCovariantOutputShape A g V B C)

include D in
/-- The actual GG31 all-slot arrow equation supplies precisely the primitive
input required by the ORIGINAL I02 global physical integral construction. -/
theorem original_first_arrow :
    ActualFirstCovariantArrowLaw B (originalCoefficients A g V C) := by
  intro r f hf hF a z hz v
  have hr : ∀ y ∈ A.arrowDomain a,
      f (A.targetChart a) (A.arrow a y) =
        (GG29Construction.orderedData A V B r).overlap a y (f (A.sourceChart a) y) := by
    intro y hy
    ext w
    rw [(GG29Construction.orderedData A V B r).overlap_apply a y hy]
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      hF a y hy (fun j => (A.derivative a y).symm (w j))
  have ho := D.ordered_arrow a z hz (f (A.sourceChart a)) (f (A.targetChart a))
    (hf _) (hf _) hr
  rw [ordered_eq_I02 A g V B C D, ordered_eq_I02 A g V B C D] at ho
  change (orderedCovariantTensor (originalCoefficients A g V C) (A.targetChart a)
    (f (A.targetChart a)) (A.arrow a z)) (fun j => (A.derivative a z) (v j)) =
      (B.transition a z) ((orderedCovariantTensor (originalCoefficients A g V C)
        (A.sourceChart a) (f (A.sourceChart a)) z) v)
  rw [ho, (GG29Construction.orderedData A V B (r+1)).overlap_apply a z hz]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
end ArrowLaw

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus ASDNormalConventions
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG06.Rescue809
open Geometry.GG02.OriginalFrame809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open GG28Construction P026Connection
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0 < n)
  (gcap : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D7 : GG07Data x d n S hn) (D8 : GG08Data x d n S hn gcap D7)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  GG39bOriginalPartition.instT2SpaceActualTwoCapAttachmentCompletion_gG39bOriginalCorePartition x d n S
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
variable [NeZero n] (D5 : GG05Data x d n S hn gcap D7.charts.beta)
  (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D20 : GG20Data x d S anchor)
  (ν : Measure ClosedBall4) (β : ℝ)
  (μ : Measure (ActualTwoCapAttachment x d S.completion))
  (D11 : GG11Data x d n S hn gcap ν β μ D7 D8)

local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local notation "C" => selectedCoefficients x d S hS hAb anchor hn D7
local notation "BM" => P026ActualBundle.model D7 gcap D5 hS hAb pos anchor hR D20
local notation "B" => (BM).native hS hAb
local notation "RC" => originalCoefficients D7.native D8.metric F C
local notation "R1" => GG29Construction.orderedData D7.native F B 1
local notation "DC" => GG31Data.ofOriginal hS hAb anchor gcap D7 D8 D5 pos hR D20

/-- Literal full-native I01 source, including both caps, every retained chart,
all actual arrows and the genuine selected adjoint fibres. -/
abbrev SourceCore := ActualNativeCores.Source D7.native F B R1

/-- The original connection/Levi-Civita input. The same D8 tensor appears in
the ordered derivatives and in every coefficient contraction of the norm. -/
def sourceForm (m : ℕ) : PreInnerProductSpace.Core ℝ
    (SourceCore x d n S hS hAb anchor hn gcap D7 D5 pos hR D20) := by
  letI : IsFiniteMeasure μ := D11.native.finite
  let D31 : GG31Data x d n S hS hAb anchor hn gcap D7 D8 BM :=
    GG31Data.ofOriginal hS hAb anchor gcap D7 D8 D5 pos hR D20
  exact globalFiniteJetPreInner (R := R1) D7.laws RC D8.metric
    (selectedCoefficients_smooth x d S hS hAb anchor hn D7)
    (P026LC.nativeLC_smooth D7.native D8.metric)
    (original_first_arrow D7.native D8.metric F B C D31) m μ

/-- I03's computed null quotient and completion of the same physical global
form, at every finite order. This is a construction, not a relabelled Hilbert
space or an assumed equivalence with the retained S completion. -/
abbrev Source (m : ℕ) := completedCore
  (sourceForm x d n S hS hAb anchor hn gcap D7 D8 D5 pos hR D20 ν β μ D11 m)

def insert (m : ℕ) : SourceCore x d n S hS hAb anchor hn gcap D7 D5 pos hR D20 →ₗ[ℝ]
    Source x d n S hS hAb anchor hn gcap D7 D8 D5 pos hR D20 ν β μ D11 m :=
  coreInsertion (sourceForm x d n S hS hAb anchor hn gcap D7 D8 D5 pos hR D20 ν β μ D11 m)

theorem insert_dense (m : ℕ) :
    DenseRange (insert x d n S hS hAb anchor hn gcap D7 D8 D5 pos hR D20 ν β μ D11 m) :=
  coreInsertion_denseRange _

/-- Exact quotient norm identity for the actual full theta core; the right
side is the constructed I02 integral over the same original GG11 measure. -/
theorem insert_norm_sq (m : ℕ)
    (s : SourceCore x d n S hS hAb anchor hn gcap D7 D5 pos hR D20) :
    ‖insert x d n S hS hAb anchor hn gcap D7 D8 D5 pos hR D20 ν β μ D11 m s‖ ^ 2 =
      (sourceForm x d n S hS hAb anchor hn gcap D7 D8 D5 pos hR D20 ν β μ D11 m).inner s s :=
  coreInsertion_norm_sq _ s

include D11 in
/-- Full-chart metric-volume readback comes from the original same-witness
GG11, with the SAME native D7 and D8; it is not postulated in sourceForm. -/
theorem same_full_chart_volume :
    GG11Fields.fullChartReadback x d n S hn gcap D7 D8 μ :=
  D11.native.fullChartReadback

theorem same_global_measure_partition :
    GG11Fields.integrationReadback x d n S hn gcap D7 D8 μ D11.native.cell :=
  D11.native.integrationReadback

#print axioms original_first_arrow
#print axioms sourceForm
#print axioms insert_dense
#print axioms insert_norm_sq
#print axioms same_full_chart_volume
end KnotHolonomy.ContractRevision20261117.SourceForward0306.D01Theta
end
