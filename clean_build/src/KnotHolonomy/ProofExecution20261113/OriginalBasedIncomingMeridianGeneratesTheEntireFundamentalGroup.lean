import KnotHolonomy.ProofExecution20261113.OriginalOneTurnProjectsToAGeneratorWithEveryWhisker
import KnotHolonomy.ProofExecution20261020.Task0505MeridionalRadialLongitude
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarAdditivePeriod
import KnotHolonomy.ProofExecution20261113.OriginalIncomingUnknotComplementHasItsLiteralDiskAndPositiveCircle

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Topology
open KnotHolonomy.Topology.CircleFundamentalGroup
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12800000
set_option maxRecDepth 9000
open KnotHolonomy.ProofExecution20261113
open OriginalIncomingUnknotComplementHasItsLiteralDiskAndPositiveCircle
open OriginalOneTurnProjectsToAGeneratorWithEveryWhisker
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotBoundaryTorus KnotHolonomy.Dots.Development.SmoothTorusDescent
open KnotHolonomy.ProofExecution20261020.Task0505MeridionalRadialLongitude
open KnotHolonomy.Analysis.SU2BoundaryPlane
open scoped Manifold ContDiff
set_option maxHeartbeats 15800000

namespace KnotHolonomy.ProofExecution20261113.OriginalBasedIncomingMeridianGeneratesTheEntireFundamentalGroup

theorem the_literal_positive_meridian_on_the_incoming_unknot_generates_the_entire_actual_fundamental_group :
  let U : Representative := unknotRepresentative
    ∀ (b : Complement U) (p : (x : Complement U) → Path.Homotopic.Quotient b x)
      (a : FundamentalGroup (Complement U) b),
      ∃ n : ℤ, a = (collarBasedPositiveMeridian U b p) ^ n := by
  intro U b p a
  obtain ⟨h, _, _, hturn⟩ :=
    the_original_incoming_complement_is_the_open_disk_times_its_actual_meridian_phase
  let r := collarBaseRadius U
  have hr : 0 < r := collarBaseRadius_pos U
  have hrR : r < tubeRadius U := collarBaseRadius_lt_tube U
  let Φ := radialMeridianCircleMap U r hr hrR 1
  let m := positiveLoop.map Φ.contMDiff.continuous
  have he (t : unitInterval) : m t = positiveNormalMeridianLoop U r hr hrR 1 t := by
    apply Subtype.ext
    exact (radialMeridianCircleMap_positiveLoop U r hr hrR 1 t).trans
      (positiveNormalMeridianLoop_actual U r hr hrR 1 t).symm
  have hm (t : unitInterval) :
      (h (m t)).2 = (h (m 0)).2 * Circle.exp (2 * Real.pi * (t : ℝ)) := by
    rw [he t, he 0]
    exact hturn r hr hrR 1 t
  rw [collarBasedPositiveMeridian_eq_basedRadialMeridian]
  exact one_positive_turn_in_the_circle_coordinate_of_the_disk_product_generates_every_based_loop_class
    (Complement U) h (Φ 1) m hm b (collarRadialWhisker U b p) a

end KnotHolonomy.ProofExecution20261113.OriginalBasedIncomingMeridianGeneratesTheEntireFundamentalGroup
