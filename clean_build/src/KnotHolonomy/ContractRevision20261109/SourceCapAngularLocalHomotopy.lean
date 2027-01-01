import KnotHolonomy.ContractRevision20261109.SourceCapAngularInverseCoordinates
import KnotHolonomy.ContractRevision20261109.SourceNormalLinearization
import KnotHolonomy.ContractRevision20261109.SourceCapNormalClockHomotopy

/-! The actual angular inverse readout has an internally chosen punctured
radius and a jointly continuous nonzero homotopy to its positive SOURCE
diagonal derivative. This is a finite neighborhood statement, not merely
an infinitesimal orientation calculation. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapAngularLocalHomotopy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapAngularNormalBox SourceCapAngularNormalDifferential SourceCapAngularInverseCoordinates
open SourceNormalLinearization SourceCapNormalClockHomotopy SourcePuncturedComplexRadial
open SourceContractiblePairBoundary

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capAngularInverseDomain (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) : Set (ℝ×ℝ) :=
  (capAngularNormalPoint x d p) ⁻¹' (capSourceInteriorLocalDiffeo x d p hp).target

theorem capAngularInverseDomain_open (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    IsOpen (capAngularInverseDomain x d p hp) :=
  (capSourceInteriorLocalDiffeo x d p hp).open_target.preimage
    ((capAngularNormalPoint_continuous x d).comp (continuous_const.prodMk continuous_id))

theorem capAngularInverseDomain_zero (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    (0:ℝ×ℝ)∈capAngularInverseDomain x d p hp := by
  change capAngularNormalPoint x d p 0∈(capSourceInteriorLocalDiffeo x d p hp).target
  rw [capAngularNormalPoint_axis]
  exact capSourceInteriorLocalDiffeo_zero_target x d p hp

theorem capAngularInverseCoordinates_continuousOn (p : CapSurface x)
    (hp : boundaryModel.IsInteriorPoint p) :
    ContinuousOn (capAngularInverseCoordinates x d p hp) (capAngularInverseDomain x d p hp) := by
  have hi:=((capSourceInteriorLocalDiffeo x d p hp).contMDiffOn_invFun).continuousOn
  exact hi.snd.comp
    (((capAngularNormalPoint_continuous x d).comp (continuous_const.prodMk continuous_id)).continuousOn)
    (fun _ h=>h)

theorem exists_capAngularLinearizationRadius (p : CapSurface x)
    (hp : boundaryModel.IsInteriorPoint p) :
    ∃ r:ℝ,0<r ∧ r≤capAngularBoxWidth x d ∧
      (∀w:ℝ×ℝ,‖w‖≤r→w∈capAngularInverseDomain x d p hp) ∧
      ∀w:ℝ×ℝ,‖w‖≤r→w≠0→∀s:I,
        normalLinearBlend (angularQuotientEquiv x d p) (capAngularInverseCoordinates x d p hp) s w≠0 := by
  obtain ⟨a,ha,hbound⟩:=exists_normalLinearization_radius (angularQuotientEquiv x d p)
    (capAngularInverseCoordinates x d p hp) (capAngularInverseCoordinates_zero x d p hp)
    (capAngularInverseCoordinates_hasFDerivAt x d p hp)
  obtain ⟨b,hb,hball⟩:=Metric.mem_nhds_iff.mp
    ((capAngularInverseDomain_open x d p hp).mem_nhds (capAngularInverseDomain_zero x d p hp))
  refine ⟨min a (min (b/2) (capAngularBoxWidth x d)),
    lt_min ha (lt_min (half_pos hb) (capAngularBoxWidth_pos x d)),
    (min_le_right _ _).trans (min_le_right _ _),?_,?_⟩
  · intro w hw
    apply hball
    rw [mem_ball,dist_zero_right]
    exact (hw.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hb)
  · intro w hw hw0 s
    exact hbound w (hw.trans (min_le_left _ _)) hw0 s

def capAngularLinearizationRadius (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) : ℝ :=
  (exists_capAngularLinearizationRadius x d p hp).choose

theorem capAngularLinearizationRadius_pos (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    0<capAngularLinearizationRadius x d p hp :=
  (exists_capAngularLinearizationRadius x d p hp).choose_spec.1

theorem capAngularLinearizationRadius_box (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    capAngularLinearizationRadius x d p hp≤capAngularBoxWidth x d :=
  (exists_capAngularLinearizationRadius x d p hp).choose_spec.2.1

theorem capAngularLinearizationRadius_domain (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p)
    (w : ℝ×ℝ) (hw : ‖w‖≤capAngularLinearizationRadius x d p hp) :
    w∈capAngularInverseDomain x d p hp :=
  (exists_capAngularLinearizationRadius x d p hp).choose_spec.2.2.1 w hw

theorem capAngularLinearizationRadius_nonzero (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p)
    (w : ℝ×ℝ) (hw : ‖w‖≤capAngularLinearizationRadius x d p hp) (hw0 : w≠0) (s : I) :
    normalLinearBlend (angularQuotientEquiv x d p) (capAngularInverseCoordinates x d p hp) s w≠0 :=
  (exists_capAngularLinearizationRadius x d p hp).choose_spec.2.2.2 w hw hw0 s

abbrev CapAngularSmallPuncture (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :=
  {w:ℝ×ℝ // ‖w‖≤capAngularLinearizationRadius x d p hp ∧ w≠0}

def capAngularSmallReadout (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    C(CapAngularSmallPuncture x d p hp,ℝ×ℝ) where
  toFun w:=capAngularInverseCoordinates x d p hp w.val
  continuous_toFun:=(capAngularInverseCoordinates_continuousOn x d p hp).comp_continuous
    continuous_subtype_val (fun w=>capAngularLinearizationRadius_domain x d p hp w.val w.property.1)

def capAngularFiniteLinearization (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    C(I×CapAngularSmallPuncture x d p hp,complexPuncturedPair.snd) where
  toFun q:=⟨normalPairComplex (normalLinearBlend (angularQuotientEquiv x d p)
    (capAngularInverseCoordinates x d p hp) q.1 q.2.val),
    normalPairComplex_nonzero _ (capAngularLinearizationRadius_nonzero x d p hp
      q.2.val q.2.property.1 q.2.property.2 q.1)⟩
  continuous_toFun:=by
    have hw:Continuous (fun q:I×CapAngularSmallPuncture x d p hp=>q.2.val):=
      continuous_subtype_val.comp continuous_snd
    have hL:Continuous (fun q:I×CapAngularSmallPuncture x d p hp=>angularQuotientEquiv x d p q.2.val):=
      (angularQuotientEquiv x d p).continuous.comp hw
    have hf:Continuous (fun q:I×CapAngularSmallPuncture x d p hp=>capAngularInverseCoordinates x d p hp q.2.val):=
      (capAngularSmallReadout x d p hp).continuous.comp continuous_snd
    exact (normalPairComplex_continuous.comp
      (hL.add ((continuous_subtype_val.comp continuous_fst).smul (hf.sub hL)))).subtype_mk _

theorem capAngularFiniteLinearization_zero (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p)
    (w : CapAngularSmallPuncture x d p hp) :
    (capAngularFiniteLinearization x d p hp (0,w)).val=
      normalPairComplex (angularQuotientEquiv x d p w.val) := by
  change normalPairComplex (normalLinearBlend _ _ 0 w.val)=_
  rw [normalLinearBlend_zero]

theorem capAngularFiniteLinearization_one (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p)
    (w : CapAngularSmallPuncture x d p hp) :
    (capAngularFiniteLinearization x d p hp (1,w)).val=
      normalPairComplex (capAngularInverseCoordinates x d p hp w.val) := by
  change normalPairComplex (normalLinearBlend _ _ 1 w.val)=_
  rw [normalLinearBlend_one]

#print axioms exists_capAngularLinearizationRadius
#print axioms capAngularFiniteLinearization
end KnotHolonomy.ContractRevision20261109.SourceCapAngularLocalHomotopy
