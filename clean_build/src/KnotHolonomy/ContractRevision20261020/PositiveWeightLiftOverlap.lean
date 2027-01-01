import KnotHolonomy.ContractRevision20261020.PositiveWeights
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
Actual chart compatibility transports local regularity of a canonical scalar
lift. The ambient scalar itself is arbitrary; it is not assumed smooth.

The supplied OrbifoldAtlas.overlap is used literally, together with the
OrbifoldTransition's smooth change of coordinates and actual base agreement.
This transfers already established local regularity; it does not prove the
remaining high-axis regularity or supply an admissible weight.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : ASDSectors.FramedSU2Bundle.{u} d G)
variable {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)

/-- Transfer along the actual smooth overlap above the same actual base point.
No ordinary or orbifold regularity of rho is assumed outside the target germ. -/
theorem ambientScalarLift_contDiffAt_of_overlap
    (rho : Completion.Ambient d → ℝ)
    (s t : Completion.Surface d) (z w : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource G nu (atlas.charts s).chart)
    (hw : w ∈ ASDGeometry.uniformizingSource G nu (atlas.charts t).chart)
    (hbase : ASDGeometry.uniformizingMap G nu (atlas.charts s).chart z =
      ASDGeometry.uniformizingMap G nu (atlas.charts t).chart w)
    (h : ContDiffAt ℝ ∞
      (fun v => rho (ASDGeometry.uniformizingMap G nu (atlas.charts t).chart v)) w) :
    ContDiffAt ℝ ∞
      (fun v => rho (ASDGeometry.uniformizingMap G nu (atlas.charts s).chart v)) z := by
  obtain ⟨F, hzF, hFz⟩ := atlas.overlap s t z w hz hw hbase
  have htarget : ContDiffAt ℝ ∞
      (fun v => rho (ASDGeometry.uniformizingMap G nu (atlas.charts t).chart v))
      (F.change z) := by
    rw [hFz]
    exact h
  have hcomp := htarget.comp z
    (F.smooth.contDiffAt (F.change.open_source.mem_nhds hzF))
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [F.change.open_source.mem_nhds hzF] with v hv
  exact congrArg rho (F.base_agreement v hv).symm

/-- Canonical lift regularity depends only on the actual base germ, not on
which supplied atlas chart or which same-base covering point is chosen. -/
theorem ambientScalarLift_contDiffAt_iff_of_same_base
    (rho : Completion.Ambient d → ℝ)
    (s t : Completion.Surface d) (z w : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource G nu (atlas.charts s).chart)
    (hw : w ∈ ASDGeometry.uniformizingSource G nu (atlas.charts t).chart)
    (hbase : ASDGeometry.uniformizingMap G nu (atlas.charts s).chart z =
      ASDGeometry.uniformizingMap G nu (atlas.charts t).chart w) :
    ContDiffAt ℝ ∞
      (fun v => rho (ASDGeometry.uniformizingMap G nu (atlas.charts s).chart v)) z ↔
    ContDiffAt ℝ ∞
      (fun v => rho (ASDGeometry.uniformizingMap G nu (atlas.charts t).chart v)) w := by
  constructor
  · intro h
    exact ambientScalarLift_contDiffAt_of_overlap E atlas rho t s w z hw hz hbase.symm h
  · intro h
    exact ambientScalarLift_contDiffAt_of_overlap E atlas rho s t z w hz hw hbase h

end KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
