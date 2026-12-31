import KnotHolonomy.ProofExecution20261018.Task0302StemRemoval

/-!
# Replacing the original diagonal-zero Bowl return without changing its class

The core is the original physical `Fin.rev 0` core.  A supplied actual path
in the original Bowl joins its last attachment back to its first attachment.
Bowl contractibility constructs the return-path homotopy, and the existing
moving-basepoint homotopy removes the common original stem.  Thus the
original integral B-minus-A class is preserved at every original admissible
normal offset.  No value or framing of the Bowl contribution is inferred.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.CoreReturnReplacement

open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap TargetSeifertPairing
open IntegralSingularLoopClass IntegralTorusGaussCycle IntegralHurewiczGaussParameter
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertNegativeBowl BowlConnector StemRemoval

variable (m : ℕ) (hm : 0 < m)

abbrev ActualZeroBowlReturn :=
  Path (bowlAttachment m hm (Fin.rev (0 : Fin 2)) 1 zeroWidth)
    (bowlAttachment m hm (Fin.rev (0 : Fin 2)) 0 zeroWidth)

/-- The literal unchanged original band core followed by an actual Bowl return. -/
def closedCoreWithBowlReturn (δ : ActualZeroBowlReturn m hm) :
    Path (bowlInclusion m hm (bowlAttachment m hm (Fin.rev (0 : Fin 2)) 0 zeroWidth))
      (bowlInclusion m hm (bowlAttachment m hm (Fin.rev (0 : Fin 2)) 0 zeroWidth)) :=
  (physicalCorePath m hm (Fin.rev (0 : Fin 2))).trans
    (δ.map (bowlInclusion m hm).continuous)

private theorem original_end_homotopic (δ : ActualZeroBowlReturn m hm) :
    Path.Homotopic (endConnector m hm (Fin.rev (0 : Fin 2)))
      ((δ.map (bowlInclusion m hm).continuous).trans
        (startConnector m hm (Fin.rev (0 : Fin 2))).symm) := by
  let : ContractibleSpace (Bowl m hm) := bowl_contractibleSpace m hm
  have heB := SimplyConnectedSpace.paths_homotopic
    (bowlEndPath m hm (Fin.rev (0 : Fin 2)))
    (δ.trans (bowlStartPath m hm (Fin.rev (0 : Fin 2))).symm)
  have he := (heB.map (bowlInclusion m hm)).pathCast rfl (surfaceI_vertex m hm)
  rw [Path.map_trans, Path.cast_trans _ _ rfl rfl (surfaceI_vertex m hm),
    Path.cast_rfl_rfl, ← Path.map_symm, Path.cast_symm] at he
  exact he

private theorem original_loop_homotopic_conjugate (δ : ActualZeroBowlReturn m hm) :
    Path.Homotopic (carrierLoop m hm 0)
      ((startConnector m hm (Fin.rev (0 : Fin 2))).trans
        ((closedCoreWithBowlReturn m hm δ).trans
          (startConnector m hm (Fin.rev (0 : Fin 2))).symm)) := by
  let σ := startConnector m hm (Fin.rev (0 : Fin 2))
  let C := physicalCorePath m hm (Fin.rev (0 : Fin 2))
  let D := δ.map (bowlInclusion m hm).continuous
  have h := (Path.Homotopic.refl σ).hcomp
    ((Path.Homotopic.refl C).hcomp (original_end_homotopic m hm δ))
  exact h.trans ((Path.Homotopic.refl σ).hcomp
    ⟨(Path.Homotopy.transAssoc C D σ.symm).symm⟩)

/-- The period-one original circle is freely homotopic to the same core and
the actual chosen Bowl return.  The first attachment is the new basepoint. -/
def originalCircle_closedCoreWithReturnHomotopy (δ : ActualZeroBowlReturn m hm) :
    (carrierCircle m hm 0).Homotopy
      (closedLoopMap (closedCoreWithBowlReturn m hm δ)) :=
  (closedLoopMapHomotopy (original_loop_homotopic_conjugate m hm δ).some).trans
    (conjugateClosedLoopHomotopy (startConnector m hm (Fin.rev (0 : Fin 2)))
      (closedCoreWithBowlReturn m hm δ))

/-- The normal remains the original `positiveUnitNormal`, FIRST still uses
raw time `-ε`, and SECOND minus FIRST is pushed through the original B-A cycle. -/
theorem actualGauss00_class_eq_closedCoreWithReturn (δ : ActualZeroBowlReturn m hm)
    (ε : ℝ) (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) :
    actualGauss2ClassZ m hm 0 0 =
      mappedTorus2ClassZ (carrierLoopGaussMap m hm ε hε
        (closedLoopMap (closedCoreWithBowlReturn m hm δ))
        (closedLoopMap (closedCoreWithBowlReturn m hm δ))) := by
  rw [← actualTargetGaussMap_class_eq_canonical m hm ε hε 0 0,
    ← carrierLoopGaussMap_original m hm ε hε 0 0]
  exact carrierLoopGaussClass_eq_of_homotopy m hm ε hε
    (originalCircle_closedCoreWithReturnHomotopy m hm δ)
    (originalCircle_closedCoreWithReturnHomotopy m hm δ)

end KnotHolonomy.ProofExecution20261018.Task0302.CoreReturnReplacement
