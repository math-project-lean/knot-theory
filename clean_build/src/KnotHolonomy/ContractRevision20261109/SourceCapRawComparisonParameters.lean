import KnotHolonomy.ContractRevision20261109.SourceCapRawRibbonSign
import KnotHolonomy.ContractRevision20261109.SourceCapFiniteSignedNormal

/-! Actual common raw steps and their SAME angular inverse coordinates on
the compact original core. The return path includes the zero section, and
the whole family is jointly continuous before choosing any loop. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapRawComparisonParameters
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry SurfaceLocalGeometry
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualSeifertCap
open SourceActualCapCoorientation SourceActualCurtainNormalRibbon
open SourceActualCurtainRibbonInjectivity SourceCapInteriorMembrane SourceCapAngularNormalBox
open SourceCapRawOffsetRibbon SourceCapRawRibbonDerivative SourceCapRawRibbonSign
open SourceCapFiniteRepresentativeLocation SourceCapFiniteLocalSlide
open SourceCapOneSidedLevelHomotopy

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capRawComparisonStep : ℝ := capRawComparisonRadius x d/2

theorem capRawComparisonStep_pos : 0<capRawComparisonStep x d :=
  div_pos (capRawComparisonRadius_pos x d) (by norm_num)

theorem capRawComparisonStep_le : capRawComparisonStep x d≤capRawComparisonRadius x d := by
  unfold capRawComparisonStep
  linarith [capRawComparisonRadius_pos x d]

def capRawSignedStep (positive : Bool) : ℝ := capFiniteBodyOffset (capRawComparisonStep x d) positive

theorem capRawSignedStep_norm (positive : Bool) :
    ‖capRawSignedStep x d positive‖=capRawComparisonStep x d :=
  finiteBodyOffset_norm _ (capRawComparisonStep_pos x d).le positive

theorem capRawSignedStep_bound (positive : Bool) :
    ‖capRawSignedStep x d positive‖≤capRawComparisonRadius x d := by
  rw [capRawSignedStep_norm]
  exact capRawComparisonStep_le x d

theorem capRawSignedStep_ne_zero (positive : Bool) : capRawSignedStep x d positive≠0 := by
  cases positive <;> simp [capRawSignedStep,capFiniteBodyOffset,(capRawComparisonStep_pos x d).ne']

theorem capRawReturnTime_bound (positive : Bool) (s : I) :
    ‖(1-(s:ℝ))*capRawSignedStep x d positive‖≤capRawComparisonRadius x d := by
  rw [norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr s.property.2)]
  have h:(1-(s:ℝ))*‖capRawSignedStep x d positive‖≤‖capRawSignedStep x d positive‖:=by
    have hn:=norm_nonneg (capRawSignedStep x d positive)
    nlinarith [s.property.1]
  exact h.trans (capRawSignedStep_bound x d positive)

def capRawReturnParameters (positive : Bool) : C(I×CapInteriorCore x d,CapSurface x × ℝ) where
  toFun q:=capRawRibbonParameters x d (q.2.val,(1-(q.1:ℝ))*capRawSignedStep x d positive)
  continuous_toFun:=by
    have hC:Continuous (fun q:I×CapInteriorCore x d=>
        (q.2.val,(1-(q.1:ℝ))*capRawSignedStep x d positive)):=by fun_prop
    exact (capRawRibbonParameters_smooth x d).continuousOn.comp_continuous hC
      (fun q=>capRawComparisonRadius_domain x d q.2.val q.2.property _
        (capRawReturnTime_bound x d positive q.1))

def capRawEndpointParameters (positive : Bool) : C(CapInteriorCore x d,CapSurface x × ℝ) :=
  (capRawReturnParameters x d positive).comp
    ((ContinuousMap.const (CapInteriorCore x d) (0:I)).prodMk (ContinuousMap.id _))

theorem capRawEndpointParameters_value (positive : Bool) (p : CapInteriorCore x d) :
    capRawEndpointParameters x d positive p=
      capRawRibbonParameters x d (p.val,capRawSignedStep x d positive) := by
  change capRawRibbonParameters x d (p.val,(1-(0:ℝ))*capRawSignedStep x d positive)=_
  rw [sub_zero,one_mul]

theorem capRawReturnParameters_zero (positive : Bool) (p : CapInteriorCore x d) :
    capRawReturnParameters x d positive (0,p)=capRawEndpointParameters x d positive p := rfl

theorem capRawReturnParameters_one (positive : Bool) (p : CapInteriorCore x d) :
    capRawReturnParameters x d positive (1,p)=(p.val,0) := by
  change capRawRibbonParameters x d (p.val,(1-(1:ℝ))*capRawSignedStep x d positive)=_
  rw [sub_self,zero_mul]
  exact capRawRibbonParameters_zero x d p.val (capClampCore_interior x d p.val p.property)

theorem capRawEndpointParameters_readback (positive : Bool) (p : CapInteriorCore x d) :
    curtainNormalRibbon x d (capRawEndpointParameters x d positive p)=
      capRawOffsetSphere x d (p.val,capRawSignedStep x d positive) := by
  rw [capRawEndpointParameters_value]
  exact capRawRibbonParameters_readback x d _
    (capRawComparisonRadius_domain x d p.val p.property _ (capRawSignedStep_bound x d positive))

theorem capRawEndpointParameters_normal_bound (positive : Bool) (p : CapInteriorCore x d) :
    ‖(capRawEndpointParameters x d positive p).2‖≤curtainRibbonWidth x d := by
  rw [capRawEndpointParameters_value]
  exact (capRawRibbonParameters_normal_bound x d _
    (capRawComparisonRadius_domain x d p.val p.property _ (capRawSignedStep_bound x d positive))).le

theorem capRawEndpointParameters_same_side (a : ℝ) (ha : 0<a)
    (positive : Bool) (p : CapInteriorCore x d) :
    (0<(capRawEndpointParameters x d positive p).2 ∧ 0<capFiniteBodyOffset a positive) ∨
      ((capRawEndpointParameters x d positive p).2<0 ∧ capFiniteBodyOffset a positive<0) := by
  rw [capRawEndpointParameters_value]
  have hs:=capRawRibbonNormal_sign x d p.val p.property _ (capRawSignedStep_bound x d positive)
  change (0<(capRawRibbonParameters x d (p.val,capRawSignedStep x d positive)).2 ↔ _ ) ∧
      ((capRawRibbonParameters x d (p.val,capRawSignedStep x d positive)).2<0 ↔ _) at hs
  cases positive with
  | false =>
    exact Or.inr ⟨hs.2.mpr (by simpa only [capRawSignedStep,capFiniteBodyOffset,
      Bool.false_eq_true,reduceIte] using (neg_neg_of_pos (capRawComparisonStep_pos x d))),
      by simpa only [capFiniteBodyOffset,Bool.false_eq_true,reduceIte] using neg_neg_of_pos ha⟩
  | true =>
    exact Or.inl ⟨hs.1.mpr (by simpa only [capRawSignedStep,capFiniteBodyOffset,reduceIte]
      using capRawComparisonStep_pos x d),by simpa only [capFiniteBodyOffset,reduceIte] using ha⟩

#print axioms capRawReturnParameters
#print axioms capRawEndpointParameters_same_side
end KnotHolonomy.ContractRevision20261109.SourceCapRawComparisonParameters
