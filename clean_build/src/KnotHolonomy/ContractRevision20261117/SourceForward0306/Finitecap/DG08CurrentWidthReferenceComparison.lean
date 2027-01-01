import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentClampSphereHomotopy
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapIntrinsicCollar SourceCapBranchedCarrier
open CurrentSphereGeometry CurrentSphereCycle CurrentSphereInterpolation CurrentLoopCircle

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (n : ℕ) (hn : 0 < n)

private theorem currentReference_pos : 0 < currentClampWidth x d :=
  div_pos (capCollarWidth_pos x d) (by norm_num)

private theorem currentReference_lt : currentClampWidth x d < capCollarWidth x d := by
  unfold currentClampWidth
  linarith [capCollarWidth_pos x d]

/-- Historical *scalar formula* on the current common intrinsic collar:
the archive takes the boundary surface-pair width, then two successive
quarters. The input is not identified with any differently typed native constant. -/
def historicalClampScalar (w : ℝ) : ℝ := (w/4)/4

private theorem historicalClampScalar_pos {w : ℝ} (hw : 0 < w) :
    0 < historicalClampScalar w := by unfold historicalClampScalar; positivity

private theorem historicalClampScalar_lt {w : ℝ} (hw : 0 < w) (h : w < capCollarWidth x d) :
    historicalClampScalar w < capCollarWidth x d := by
  unfold historicalClampScalar
  linarith

def currentArchiveFormulaCircle (w : ℝ) (hw : 0 < w) (h : w < capCollarWidth x d) (i : Fin 2) :
    C(Circle,ActualInteriorMouthSource x d) :=
  currentClampedOriginalCircle x d (historicalClampScalar w) (historicalClampScalar_lt x d hw h)
    (historicalClampScalar_pos hw) i

def currentArchiveFormulaSphere (w : ℝ) (hw : 0 < w) (h : w < capCollarWidth x d) (j : Fin n) (i : Fin 2) :
    C(Sphere2,ActualCapInterior x d n hn) :=
  currentNumberedInteriorSphere x d n hn j (currentArchiveFormulaCircle x d w hw h i)

def currentArchiveFormulaSphereHomotopy
    (w : ℝ) (hw : 0 < w) (h : w < capCollarWidth x d) (j : Fin n) (i : Fin 2) :
    (currentArchiveFormulaSphere x d n hn w hw h j i).Homotopy
      (currentOrderedInteriorSphere x d n hn j i) :=
  currentOrderedClampSphereHomotopy x d n hn (historicalClampScalar w) (currentClampWidth x d)
    (historicalClampScalar_lt x d hw h) (currentReference_lt x d)
    (historicalClampScalar_pos hw) (currentReference_pos x d) i j

theorem currentArchiveFormula_positive_push
    (w : ℝ) (hw : 0 < w) (h : w < capCollarWidth x d) (j : Fin n) (i : Fin 2) :
    (HomologicalComplex.homologyMap
      (chainMap (currentArchiveFormulaSphere x d n hn w hw h j i)) 2).hom currentPositiveSphereGenerator =
      (currentInteriorAdjacentClass x d n hn
        (currentNumberedRadialSheet x d n hn (currentPreviousSheet n j))
        (currentNumberedRadialSheet x d n hn j) (originalInteriorCircle x d i)).hom (ULift.up (1:ℚ)) := by
  have hpush := congrArg (fun k => k.hom (ULift.up (1:ℚ)))
    (sphereMembraneClass_eq_of_homotopy (currentArchiveFormulaSphereHomotopy x d n hn w hw h j i))
  exact hpush.trans (currentOrderedSphere_push_positive_generator x d n hn j i)

#print axioms currentArchiveFormulaSphereHomotopy
#print axioms currentArchiveFormula_positive_push
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
