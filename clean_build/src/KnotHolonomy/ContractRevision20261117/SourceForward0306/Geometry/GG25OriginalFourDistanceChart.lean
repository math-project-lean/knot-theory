import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25TupleDistanceInversion
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25PhysicalFourRegularAnchors
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25NearbyAnchorSmoothPairs
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeNormalCoverMetricRegularity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open GC03 GC04
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)
open GC06 Geometry.GG13 KnotHolonomy.ContractRevision20261020.NativeOriginalConeCoverMetric
theorem actual_four_distance_chart (hS : S.GeometryConditions) (e : Coord 4 ≃L[ℝ] Model 4)
    (U : Set (Model 4)) (oU : IsOpen U) (K : Set (Coord 4)) (kK : IsCompact K) (inside : K ⊆ e ⁻¹' U)
    (c : Coord 4) (hc : c∈interior K) (N : Set (Coord 4)) (oN : IsOpen N) (cn : c∈N) :
    let F := fun w : Phase 4 => ((Geometry.GG25Canonical.nativePieceDistance x d S p U (e w.1) (e w.2)).toReal)^2
    ∃ (a : Fin 4 → Coord 4) (H : OpenPartialHomeomorph (Coord 4) (Coord 4)),
      (∀ i, a i∈N ∧ normalProjection (e (a i))≠0) ∧
      (H : Coord 4 → Coord 4)=(fun y i => F (a i,y)) ∧ c∈H.source ∧
      ContDiffAt ℝ ∞ (H.symm : Coord 4 → Coord 4) (H c) := by
  intro F
  obtain ⟨W,ow,cw,smooth⟩ := physical_joint_smooth_window x d S p hS e U oU K kK inside c hc
  obtain ⟨a,B,law⟩ := actual_four_regular_anchor_covectors x d S p hS e U oU K kK inside c hc (N ∩ W) (oN.inter ow) ⟨cn,cw⟩
  obtain ⟨H,eq,ch,sm⟩ := tuple_inverse_of_anchor_basis F a c (fun i => smooth _ (law i).1.2) B (fun i => (law i).2.2)
  exact ⟨a,H,fun i => ⟨(law i).1.1,(law i).2.1⟩,eq,ch,sm⟩
#print axioms actual_four_distance_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
