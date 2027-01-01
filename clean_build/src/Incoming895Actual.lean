import Outgoing895Actual
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03 GC06
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001

theorem incoming895_same_chart_smooth (center : incomingCapBall)
    (es : Coord 4 ≃L[ℝ] Model 4) (et : Coord 4 ≃L[ℝ] E4)
    (P : OpenPartialHomeomorph (Coord 4) (Coord 4)) (A : Set (Coord 4)) (oA : IsOpen A) :
    let J := incoming872CoordinateChart center et
    A⊆P.source → MapsTo P A J.source →
    ContDiffOn ℝ ∞ P A → ContDiffOn ℝ ∞ P.symm (P '' A) →
    ContMDiffOn 𝓘(ℝ,Model 4) 𝓘(ℝ,E4) ∞ (native895Forward es P J) (es '' A) ∧
    ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,Model 4) ∞ (native895Inverse es P J) (J '' (P '' A)) ∧
    IsOpen (es '' A) ∧ IsOpen (J '' (P '' A)) ∧
    LeftInvOn (native895Inverse es P J) (native895Forward es P J) (es '' A) ∧
    RightInvOn (native895Inverse es P J) (native895Forward es P J) (J '' (P '' A)) := by
  intro J sub maps hp hi
  have cj := incoming882_chart_infinite center et
  have sm := native895_smooth_readback 𝓘(ℝ,E4) es P J A oA sub maps hp hi cj.1 cj.2
  have dm := native895_domains_and_inverse es P J A oA sub maps
  exact ⟨sm.1,sm.2,dm.1,dm.2.1,dm.2.2.2.2.1,dm.2.2.2.2.2⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
