import KnotHolonomy.ProofExecution20261018.Task0302
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Actual same-carrier Bowl connector replacement using original port angles,
one shared original stem, and the unchanged physical band cores.
The original actual Gauss class is preserved; no numerical value is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.BowlConnector
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap TargetSeifertPairing IntegralHurewiczGaussParameter
open IntegralSingularLoopClass IntegralTorusGaussCycle
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine
open DoubleTwistSeifertPositiveBandSurface DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertGlobalPortSources
open DoubleTwistSeifertCarrierEndTrimming (endRadius_pos)
variable (m : ℕ) (hm : 0 < m)

/-- The original zero-width Bowl attachment is the actual boundary-circle point. -/
theorem boundary_attachment (p e : Fin 2) :
    bowlBoundaryCircle m hm (portSource m hm (physicalEnd p e) 0) =
      bowlAttachment m hm p e zeroWidth := by
  apply Subtype.ext
  rw [bowlBoundaryCircle_port_axis m hm (physicalEnd p e) 0 (by
    constructor <;> nlinarith [endRadius_pos m hm (physicalEnd p e)])]
  change portFoldAmbient m hm (physicalEnd p e) (0, 0) =
    portGraph m hm (physicalEnd p e) (endY m hm p e zeroWidth)
  rw [zeroWidth, endY_zero, portGraph_fold_axis]

/-- Explicit actual boundary path, using the original real port angles. -/
def boundaryArc (p e q d : Fin 2) :
    Path (bowlAttachment m hm p e zeroWidth) (bowlAttachment m hm q d zeroWidth) where
  toFun t := bowlBoundaryCircle m hm (Circle.exp
    ((1 - (t : ℝ)) * portAngle m hm (physicalEnd p e) 0 +
      (t : ℝ) * portAngle m hm (physicalEnd q d) 0))
  continuous_toFun :=
    (bowlBoundaryCircle_continuous m hm).comp
      (Circle.exp.continuous.comp (by fun_prop))
  source' := by
    simpa only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, portSource] using
      boundary_attachment m hm p e
  target' := by
    simpa only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, portSource] using
      boundary_attachment m hm q d

/-- The original chosen contraction path, retained as a Bowl path before inclusion. -/
def bowlStartPath (p : Fin 2) :
    Path (bowlBase m hm) (bowlAttachment m hm p 0 zeroWidth) where
  toFun t := bowlContraction m hm (unitInterval.symm t, bowlAttachment m hm p 0 zeroWidth)
  continuous_toFun := (bowlContraction m hm).continuous.comp
    (unitInterval.symmHomeomorph.continuous.prodMk continuous_const)
  source' := by
    simpa only [unitInterval.symm_zero, ContinuousMap.const_apply] using
      (bowlContraction m hm).apply_one (bowlAttachment m hm p 0 zeroWidth)
  target' := by
    simpa only [unitInterval.symm_one, ContinuousMap.id_apply] using
      (bowlContraction m hm).apply_zero (bowlAttachment m hm p 0 zeroWidth)

def bowlEndPath (p : Fin 2) :
    Path (bowlAttachment m hm p 1 zeroWidth) (bowlBase m hm) where
  toFun t := bowlContraction m hm (t, bowlAttachment m hm p 1 zeroWidth)
  continuous_toFun := (bowlContraction m hm).continuous.comp
    (continuous_id.prodMk continuous_const)
  source' := by
    simpa only [ContinuousMap.id_apply] using
      (bowlContraction m hm).apply_zero (bowlAttachment m hm p 1 zeroWidth)
  target' := by
    simpa only [ContinuousMap.const_apply] using
      (bowlContraction m hm).apply_one (bowlAttachment m hm p 1 zeroWidth)

theorem startConnector_eq_bowlStartPath (p : Fin 2) :
    startConnector m hm p =
      ((bowlStartPath m hm p).map (bowlInclusion m hm).continuous).cast
        (surfaceI_vertex m hm) rfl := by
  apply Path.ext
  funext t
  rfl

theorem endConnector_eq_bowlEndPath (p : Fin 2) :
    endConnector m hm p =
      ((bowlEndPath m hm p).map (bowlInclusion m hm).continuous).cast
        rfl (surfaceI_vertex m hm) := by
  apply Path.ext
  funext t
  rfl

/-- The same original core with computable boundary connectors; the sole chosen
path left is the shared original stem from surfaceBase to attachment (0,0). -/
def explicitCoreLoop (p : Fin 2) : Path (surfaceBase m hm) (surfaceBase m hm) :=
  ((startConnector m hm 0).trans
    ((boundaryArc m hm 0 0 p 0).map (bowlInclusion m hm).continuous)).trans
      ((physicalCorePath m hm p).trans
        (((boundaryArc m hm p 1 0 0).map (bowlInclusion m hm).continuous).trans
          (startConnector m hm 0).symm))

/-- No new path-equivalence hypothesis: Bowl contractibility constructs the
specific connector replacement while keeping the actual band core fixed. -/
theorem physicalCoreLoop_homotopic_explicitCoreLoop (p : Fin 2) :
    Path.Homotopic (physicalCoreLoop m hm p) (explicitCoreLoop m hm p) := by
  letI : ContractibleSpace (Bowl m hm) := bowl_contractibleSpace m hm
  have hsB := SimplyConnectedSpace.paths_homotopic (bowlStartPath m hm p)
    ((bowlStartPath m hm 0).trans (boundaryArc m hm 0 0 p 0))
  have heB := SimplyConnectedSpace.paths_homotopic (bowlEndPath m hm p)
    ((boundaryArc m hm p 1 0 0).trans (bowlStartPath m hm 0).symm)
  have hs := (hsB.map (bowlInclusion m hm)).pathCast (surfaceI_vertex m hm) rfl
  rw [Path.map_trans, Path.cast_trans _ _ (surfaceI_vertex m hm) rfl rfl,
    Path.cast_rfl_rfl] at hs
  change Path.Homotopic (startConnector m hm p)
    ((startConnector m hm 0).trans
      ((boundaryArc m hm 0 0 p 0).map (bowlInclusion m hm).continuous)) at hs
  have he := (heB.map (bowlInclusion m hm)).pathCast rfl (surfaceI_vertex m hm)
  rw [Path.map_trans, Path.cast_trans _ _ rfl rfl (surfaceI_vertex m hm),
    Path.cast_rfl_rfl, ← Path.map_symm, Path.cast_symm] at he
  change Path.Homotopic (endConnector m hm p)
    (((boundaryArc m hm p 1 0 0).map (bowlInclusion m hm).continuous).trans
      (startConnector m hm 0).symm) at he
  exact hs.hcomp ((Path.Homotopic.refl (physicalCorePath m hm p)).hcomp he)

/-- Preserve the original reversed physical-band order, without reindexing the
explicit replacement independently. -/
theorem carrierLoop_homotopic_explicitCoreLoop (i : Fin 2) :
    Path.Homotopic (carrierLoop m hm i) (explicitCoreLoop m hm (Fin.rev i)) :=
  physicalCoreLoop_homotopic_explicitCoreLoop m hm (Fin.rev i)

/-- The original actual B-minus-A Gauss class equals the class of these explicit
same-carrier loops for every admissible epsilon. The actual generated normal,
raw time -epsilon, pushed first clock, base second clock, and Fin.rev order are
all inherited from the existing original Gauss factory. -/
theorem actualGaussClass_eq_explicitCoreLoops (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (i j : Fin 2) :
    actualGauss2ClassZ m hm i j =
      mappedTorus2ClassZ (carrierLoopGaussMap m hm ε hε
        (closedLoopMap (explicitCoreLoop m hm (Fin.rev i)))
        (closedLoopMap (explicitCoreLoop m hm (Fin.rev j)))) :=
  actualGaussClass_eq_of_carrierLoop_homotopic m hm ε hε i j
    (carrierLoop_homotopic_explicitCoreLoop m hm i)
    (carrierLoop_homotopic_explicitCoreLoop m hm j)

#check boundary_attachment
#check boundaryArc
#check bowlStartPath
#check bowlEndPath
#check startConnector_eq_bowlStartPath
#check endConnector_eq_bowlEndPath
#check explicitCoreLoop
#check physicalCoreLoop_homotopic_explicitCoreLoop
#check carrierLoop_homotopic_explicitCoreLoop
#check actualGaussClass_eq_explicitCoreLoops
#print axioms boundary_attachment
#print axioms boundaryArc
#print axioms bowlStartPath
#print axioms bowlEndPath
#print axioms startConnector_eq_bowlStartPath
#print axioms endConnector_eq_bowlEndPath
#print axioms explicitCoreLoop
#print axioms physicalCoreLoop_homotopic_explicitCoreLoop
#print axioms carrierLoop_homotopic_explicitCoreLoop
#print axioms actualGaussClass_eq_explicitCoreLoops
#print physicalCoreLoop_homotopic_explicitCoreLoop
#print actualGaussClass_eq_explicitCoreLoops
end KnotHolonomy.ProofExecution20261018.Task0302.BowlConnector
