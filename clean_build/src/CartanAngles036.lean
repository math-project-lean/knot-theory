import AxisReadColour036
import TangentArea036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2640000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 10500

open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceActualCapNormalCharts SourceActualCapInteriorModel
open SourceCapFullDiskTransition SourceCapFilledProjectionNeighborhood SourceActualCapLocalNativeTube
open KnotHolonomy.ContractRevision20261110
open KnotHolonomy.Dots.SharedGeometry
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.Repair809

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)


open GG28Construction Geometry.GG02.NormalizedFamily809
open SourceActualDeckCharacter SourceActualDeckCurvature SourceAdjointTrace SourceIdentityHeatCurvature
open SourceCliffordTrace SourceHeatFourierBridge SourceFiniteFourier
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open Geometry.GG21PositiveAxisPoint Geometry.GG06.Rescue809
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)


open SourceActualTwoCapGluing001
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable [NeZero n]


open P030Original Real
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification

open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 P026Curvature

theorem cap_or_retained (β : ℝ) (i : Normalized809Index x d n S)
    (h : (normalized809Family x d n S hn β i).order ≠ 1) :
    isCapIndex x d S i ∨ ∃ (p : Completion.Surface d.disk) (r : retained949Domain x d n S p),
      i = .inr (.inr (.inl ⟨p,r⟩)) := by
  rcases i with i|i
  · exact Or.inl trivial
  rcases i with i|i
  · exact Or.inl trivial
  rcases i with i|i
  · exact Or.inr ⟨i.fst,i.snd,rfl⟩
  exact False.elim (h rfl)

theorem momentLaw.reflect {M : Hue} {r : ℝ} {v : AdjointModel}
    (a : ℝ) (h : momentLaw M r ((if a < 0 then (-1:ℝ) else 1) • v)) :
    momentLaw M r v := by
  by_cases ha : a < 0
  · rw [if_pos ha,neg_one_smul] at h
    simpa using h.smul (-1)
  · rw [if_neg ha,one_smul] at h
    exact h

theorem cartan_scaled {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E ≃ₗᵢ[ℝ] AdjointModel) (T : NativeAlternating 4 2 E)
    (ε : ℝ) : P (T ![ε • unit 0,unit 1]) = ε • P (T ![unit 0,unit 1]) := by
  have h := tangent_area T (ε • unit 0) (unit 1) (by simp [unit]) (by simp [unit])
    (by simp [unit]) (by simp [unit])
  rw [h, map_smul]
  simp [unit]

theorem cartan_frame {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E ≃ₗᵢ[ℝ] AdjointModel) (T : NativeAlternating 4 2 E)
    (R : Frame4) (a : ℝ) (ha : axisFrame R a) :
    P (T ![R (unit 0),R (unit 1)]) = axisDet R • P (T ![unit 0,unit 1]) := by
  rw [tangent_area_frame T R a ha,map_smul]

#print axioms cap_or_retained
#print axioms momentLaw.reflect
#print axioms cartan_scaled
#print axioms cartan_frame
end Knot036.Chart
end
