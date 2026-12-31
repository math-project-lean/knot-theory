import KnotHolonomy.ProofExecution20261018.Task0302StemRemoval

/-!
# Return replacement for an original diagonal entry

The same original stem-removal and actual Bowl path homotopy apply to an
arbitrary original Fin.rev physical core. This generalization is used by
original 11 after original 00 has closed. Original canonical Gauss maps,
negative raw normal offset, source clocks and integral B-minus-A class
are unchanged. No Bowl contribution or framing value is inferred.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.DiagonalCoreReturnReplacement

open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap TargetSeifertPairing
open IntegralSingularLoopClass IntegralTorusGaussCycle IntegralHurewiczGaussParameter
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertNegativeBowl BowlConnector StemRemoval

variable (m : ℕ) (hm : 0 < m) (i : Fin 2)

abbrev DiagonalBowlReturn :=
  Path (bowlAttachment m hm (Fin.rev i) 1 zeroWidth)
    (bowlAttachment m hm (Fin.rev i) 0 zeroWidth)

/-- The literal unchanged original band core followed by an actual Bowl return. -/
def closedCoreWithBowlReturn (δ : DiagonalBowlReturn m hm i) :
    Path (bowlInclusion m hm (bowlAttachment m hm (Fin.rev i) 0 zeroWidth))
      (bowlInclusion m hm (bowlAttachment m hm (Fin.rev i) 0 zeroWidth)) :=
  (physicalCorePath m hm (Fin.rev i)).trans
    (δ.map (bowlInclusion m hm).continuous)

private theorem original_end_homotopic (δ : DiagonalBowlReturn m hm i) :
    Path.Homotopic (endConnector m hm (Fin.rev i))
      ((δ.map (bowlInclusion m hm).continuous).trans
        (startConnector m hm (Fin.rev i)).symm) := by
  let : ContractibleSpace (Bowl m hm) := bowl_contractibleSpace m hm
  have heB := SimplyConnectedSpace.paths_homotopic
    (bowlEndPath m hm (Fin.rev i))
    (δ.trans (bowlStartPath m hm (Fin.rev i)).symm)
  have he := (heB.map (bowlInclusion m hm)).pathCast rfl (surfaceI_vertex m hm)
  rw [Path.map_trans, Path.cast_trans _ _ rfl rfl (surfaceI_vertex m hm),
    Path.cast_rfl_rfl, ← Path.map_symm, Path.cast_symm] at he
  exact he

private theorem original_loop_homotopic_conjugate (δ : DiagonalBowlReturn m hm i) :
    Path.Homotopic (carrierLoop m hm i)
      ((startConnector m hm (Fin.rev i)).trans
        ((closedCoreWithBowlReturn m hm i δ).trans
          (startConnector m hm (Fin.rev i)).symm)) := by
  let σ := startConnector m hm (Fin.rev i)
  let C := physicalCorePath m hm (Fin.rev i)
  let D := δ.map (bowlInclusion m hm).continuous
  have h := (Path.Homotopic.refl σ).hcomp
    ((Path.Homotopic.refl C).hcomp (original_end_homotopic m hm i δ))
  exact h.trans ((Path.Homotopic.refl σ).hcomp
    ⟨(Path.Homotopy.transAssoc C D σ.symm).symm⟩)

/-- The period-one original circle is freely homotopic to the same core and
the actual chosen Bowl return.  The first attachment is the new basepoint. -/
def originalCircle_closedCoreWithReturnHomotopy (δ : DiagonalBowlReturn m hm i) :
    (carrierCircle m hm i).Homotopy
      (closedLoopMap (closedCoreWithBowlReturn m hm i δ)) :=
  (closedLoopMapHomotopy (original_loop_homotopic_conjugate m hm i δ).some).trans
    (conjugateClosedLoopHomotopy (startConnector m hm (Fin.rev i))
      (closedCoreWithBowlReturn m hm i δ))

/-- The normal remains the original `positiveUnitNormal`, FIRST still uses
raw time `-ε`, and SECOND minus FIRST is pushed through the original B-A cycle. -/
theorem actualDiagonalGauss_class_eq_closedCoreWithReturn (δ : DiagonalBowlReturn m hm i)
    (ε : ℝ) (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) :
    actualGauss2ClassZ m hm i i =
      mappedTorus2ClassZ (carrierLoopGaussMap m hm ε hε
        (closedLoopMap (closedCoreWithBowlReturn m hm i δ))
        (closedLoopMap (closedCoreWithBowlReturn m hm i δ))) := by
  rw [← actualTargetGaussMap_class_eq_canonical m hm ε hε i i,
    ← carrierLoopGaussMap_original m hm ε hε i i]
  exact carrierLoopGaussClass_eq_of_homotopy m hm ε hε
    (originalCircle_closedCoreWithReturnHomotopy m hm i δ)
    (originalCircle_closedCoreWithReturnHomotopy m hm i δ)

end KnotHolonomy.ProofExecution20261018.Task0302.DiagonalCoreReturnReplacement
