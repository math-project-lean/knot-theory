import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentOrderedSphereReadback
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapIntrinsicCollar SourceActualCapNormalCharts
open CurrentCompactChartFamily CurrentIntervalClampHomotopy CurrentLoopCircle

def interpolatedClampWidth (a b : ℝ) (s : I) : ℝ :=
  (1-s.val)*a+s.val*b

theorem interpolatedClampWidth_bounds (a b : ℝ) (s : I) :
    min a b ≤ interpolatedClampWidth a b s ∧ interpolatedClampWidth a b s ≤ max a b := by
  have h₁ := s.property.1
  have h₂ : 0 ≤ 1-s.val := sub_nonneg.mpr s.property.2
  constructor <;> unfold interpolatedClampWidth
  · nlinarith [mul_nonneg h₂ (sub_nonneg.mpr (min_le_left a b)),
      mul_nonneg h₁ (sub_nonneg.mpr (min_le_right a b))]
  · nlinarith [mul_nonneg h₂ (sub_nonneg.mpr (le_max_left a b)),
      mul_nonneg h₁ (sub_nonneg.mpr (le_max_right a b))]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (a b : ℝ) (ha : a < capCollarWidth x d) (hb : b < capCollarWidth x d)

include ha hb in
private theorem width_lt (s : I) : interpolatedClampWidth a b s < capCollarWidth x d :=
  (interpolatedClampWidth_bounds a b s).2.trans_lt (max_lt ha hb)

private theorem width_pos (ha₀ : 0 < a) (hb₀ : 0 < b) (s : I) : 0 < interpolatedClampWidth a b s :=
  (lt_min ha₀ hb₀).trans_le (interpolatedClampWidth_bounds a b s).1

private def coordinateFamily (s : I) (q : CapCollarSource x d) : CapCollarSource x d :=
  coordinateClamp Circle _ (interpolatedClampWidth a b s) (width_lt x d a b ha hb s).le 1 q

private theorem coordinateFamily_continuous :
    Continuous (fun q : I × CapCollarSource x d => coordinateFamily x d a b ha hb q.1 q.2) := by
  apply continuous_snd.fst.prodMk
  apply Continuous.subtype_mk
  have h : Continuous (fun q : I × CapCollarSource x d =>
    max q.2.2.val (interpolatedClampWidth a b q.1)) := by
    unfold interpolatedClampWidth
    fun_prop
  exact h.congr fun q => (clampTime_one _ _).symm

theorem interpolatedClamp_continuous :
    Continuous (fun q : I × CapSurface x => currentIntrinsicCapClamp x d
      (interpolatedClampWidth a b q.1) (width_lt x d a b ha hb q.1) 1 q.2) := by
  let K : Set (CapCollarSource x d) := {q | q.2.val ≤ max a b}
  apply chartMapFamily_continuous _ _ (coordinateFamily_continuous x d a b ha hb) K
  · exact (isClosed_Iic.preimage (continuous_subtype_val.comp continuous_snd)).isCompact
  · intro q hq
    exact lt_of_le_of_lt hq (max_lt ha hb)
  · intro s q hq
    exact coordinateClamp_fixed Circle _ _ _ _ q
      ((interpolatedClampWidth_bounds a b s).2.trans (not_le.mp hq).le)
  · intro s q hq
    exact clampInterval_lt (width_lt x d a b ha hb s) 1 q.2 hq

def interpolatedStrictClamp (ha₀ : 0 < a) (hb₀ : 0 < b) :
    C(I × CapSurface x,ActualInteriorMouthSource x d) where
  toFun q := currentIntrinsicCapClampIntoInterior x d (interpolatedClampWidth a b q.1)
    (width_lt x d a b ha hb q.1) (width_pos a b ha₀ hb₀ q.1) q.2
  continuous_toFun := (interpolatedClamp_continuous x d a b ha hb).subtype_mk _

theorem interpolatedStrictClamp_zero (ha₀ : 0 < a) (hb₀ : 0 < b) (p : CapSurface x) :
    interpolatedStrictClamp x d a b ha hb ha₀ hb₀ (0,p) =
      currentIntrinsicCapClampIntoInterior x d a ha ha₀ p := by
  simp [interpolatedStrictClamp,interpolatedClampWidth]

theorem interpolatedStrictClamp_one (ha₀ : 0 < a) (hb₀ : 0 < b) (p : CapSurface x) :
    interpolatedStrictClamp x d a b ha hb ha₀ hb₀ (1,p) =
      currentIntrinsicCapClampIntoInterior x d b hb hb₀ p := by
  simp [interpolatedStrictClamp,interpolatedClampWidth]

#print axioms interpolatedStrictClamp_zero
#print axioms interpolatedStrictClamp_one
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
