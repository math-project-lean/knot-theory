import KnotHolonomy.ProofExecution20261021.Task0304BallSafePacketTopology
import KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedHomotopyEquivalence
import KnotHolonomy.Geometry.SurfaceClassificationUnderlyingDisk
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Based-loop nullhomotopy in the SAME retained slice cap.
The original genus-zero surface is recognized as the literal disk by the
existing whole-carrier theorem. Its actual given-cut homotopy equivalence
then transports contractibility to SAME P.RS. No implication from H1-zero
to simple connectedness, and no recognition of RS as a disk, is used. -/

noncomputable section
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304BallSafeCapNullhomotopy
open Set Function _root_.Topology
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceHomology
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open Task0304BallSafeDependentPacket Task0304BallSafePacketTopology
open Task0304OriginalSurfaceRetainedHomotopyEquivalence
open SurfaceClassificationUnderlyingDisk

private theorem literal_standard_disk_contractible :
    ContractibleSpace StandardDiskManifold.Disk := by
  change ContractibleSpace ↥closedD2
  exact (convex_closedBall (0 : E2) 1).contractibleSpace
    ⟨0, by simp [closedD2]⟩

/-- The original local genus-zero premise gives actual based homotopies in the
SAME retained slice cap of any supplied original bounded packet. -/
theorem ball_safe_slice_cap_loops_nullhomotopic
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w)
    (gr0 : HasClassicalGenus w.surface.core 0) :
    ContractibleSpace ↥P.RS ∧
      ∀ (x : ↥P.RS) (gamma : Path x x), gamma.Homotopic (Path.refl x) := by
  classical
  obtain ⟨haF,haFeps,haS,haSeps,hRemaining⟩ :=
    ball_safe_packet_actual_retained_h1 m hm h2 w P
  have hgenus : HasHomologicalGenus w.surface.core.carrier 0 :=
    (surface_hasClassicalGenus_iff w.surface 0).mp gr0
  obtain ⟨d⟩ := actualCore_genusZero_underlying_disk w.surface.core
    (surface_boundary_connected w.surface) hgenus
  letI : ContractibleSpace StandardDiskManifold.Disk := literal_standard_disk_contractible
  letI : ContractibleSpace w.surface.core.carrier := d.contractibleSpace
  obtain ⟨rS,HS,hFixS,hLeftS,eS,heSr,heSi,LS,hLS,hDimS,hGenusS⟩ :=
    original_surface_retained_homotopy_equivalence w.surface P.aS haS haSeps
  letI : ContractibleSpace ↥P.RS := eS.symm.contractibleSpace
  refine ⟨inferInstance,?_⟩
  intro x gamma
  exact SimplyConnectedSpace.paths_homotopic gamma (Path.refl x)

end KnotHolonomy.ProofExecution20261021.Task0304BallSafeCapNullhomotopy
