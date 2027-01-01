import P026GG32Whole
import P026GG31Whole

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function MeasureTheory
open scoped Topology ContDiff Matrix BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeAdjointModelIdentification
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG13Physical GG28Construction GG29Construction
open P026Connection P026Curvature P026ArrowCurvature P026Hodge
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (hn : 0 < n)
  (gcap : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D7 : GG07Data x d n S hn) (D8 : GG08Data x d n S hn gcap D7)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
variable (ν : Measure ClosedBall4) (β : ℝ)
  (μ : Measure (ActualTwoCapAttachment x d S.completion))
  (D11 : GG11Data x d n S hn gcap ν β μ D7 D8)
  (M : GG28Construction.ModelBundle x d S anchor hn D7)
local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local notation "C" => selectedCoefficients x d S hS hAb anchor hn D7
local notation "B" => M.native hS hAb


namespace GG32Data
variable (D32 : GG32Data x d S hS hAb anchor hn gcap D7 D8 ν β μ D11 M)
  (D31 : GG31Data x d n S hS hAb anchor hn gcap D7 D8 M)

/-- The commutator of the ACTUAL GG31 rank-zero operator equals the
adjoint action of this SAME GG32 curvature, on every original chart. -/
theorem actual_GG31_commutator (i : D7.native.Chart) (s : E4 → F i)
    (hs : ContDiffOn ℝ ∞ s (D7.native.domain i))
    (z : E4) (hz : z ∈ D7.native.domain i) (v w : E4) :
    D31.ordered i
      (P026SelectedDerivative.rankZero x d S hS hAb anchor hn D7 i
        (fun y => D31.ordered i (P026SelectedDerivative.rankZero x d S hS hAb anchor hn D7 i s) y ![w])) z ![v] -
    D31.ordered i
      (P026SelectedDerivative.rankZero x d S hS hAb anchor hn D7 i
        (fun y => D31.ordered i (P026SelectedDerivative.rankZero x d S hS hAb anchor hn D7 i s) y ![v])) z ![w] =
    (B).bracket i (D32.curvature i z ![v,w]) (s z) := by
  have hsz := hs.contDiffAt ((D7.native.domain_open i).mem_nhds hz)
  have hCz := (selectedCoefficients_smooth x d S hS hAb anchor hn D7 i).contDiffAt
    ((D7.native.domain_open i).mem_nhds hz)
  have hd (a : E4) : ContDiffAt ℝ ∞ (fun y => localDerivative (C i) s y a) z :=
    ((hsz.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).add
      ((hCz.clm_apply contDiffAt_const).clm_apply hsz)
  have hp (a b : E4) :
      D31.ordered i
        (P026SelectedDerivative.rankZero x d S hS hAb anchor hn D7 i
          (fun y => D31.ordered i (P026SelectedDerivative.rankZero x d S hS hAb anchor hn D7 i s) y ![b])) z ![a] =
      localDerivative (C i) (fun y => localDerivative (C i) s y b) z a := by
    let t : E4 → F i := fun y => D31.ordered i
      (P026SelectedDerivative.rankZero x d S hS hAb anchor hn D7 i s) y ![b]
    have he : t =ᶠ[𝓝 z] (fun y => localDerivative (C i) s y b) := by
      filter_upwards [(D7.native.domain_open i).mem_nhds hz] with y hy
      exact D31.ordered_rankZero i s y b
        ((hs.contDiffAt ((D7.native.domain_open i).mem_nhds hy)).differentiableAt (by simp))
    have ht : DifferentiableAt ℝ t z :=
      ((hd b).differentiableAt (by simp)).congr_of_eventuallyEq he
    change D31.ordered i (P026SelectedDerivative.rankZero x d S hS hAb anchor hn D7 i t) z ![a] = _
    rw [D31.ordered_rankZero i t z a ht]
    unfold localDerivative
    rw [he.fderiv_eq, he.self_of_nhds]
    rfl
  rw [hp v w, hp w v]
  exact D32.commutator i s hs z hz v w

end GG32Data
#print axioms GG32Data.actual_GG31_commutator
end KnotHolonomy.ContractRevision20261117.SourceForward0306
