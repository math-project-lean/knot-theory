import KnotHolonomy.ContractRevision20261109.SourceIntrinsicCollarClamp
import KnotHolonomy.ContractRevision20261109.SourceActualCurtainMembraneH1

/-! Move every original loop into ONE actual compact interior core by the
existing collar homotopy. The SAME original membrane H2 class is preserved
by its actual monic MV boundary. The outward radial margin is supplied
internally, before loops, cover order, or analytic parameters. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function CategoryTheory Topology Manifold Metric
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapInteriorMembrane
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapRadialCurtain SourceActualCapUniformInjectivity
open SourceCurtainTrimmedBase SourceIntrinsicCollarClamp SourceActualCapSlitSheets
open SourceActualCapMembraneCycle SourceActualCapH2Kernel SourceActualCurtainMembraneH1

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capInteriorClamp : C(CapSurface x,CapSurface x) where
  toFun:=capClamp x d (1:I)
  continuous_toFun:=(capClamp_continuous x d).comp
    ((continuous_const (y:=(1:I))).prodMk continuous_id)

def capInteriorClampHomotopy :
    (ContinuousMap.id (CapSurface x)).Homotopy (capInteriorClamp x d) where
  toFun q:=capClamp x d q.1 q.2
  continuous_toFun:=capClamp_continuous x d
  map_zero_left:=capClamp_zero x d
  map_one_left:=fun _=>rfl

theorem capInteriorClamp_H1 :
    H1Functor.map (TopCat.ofHom (capInteriorClamp x d))=𝟙 (H1Object (CapSurface x)) := by
  exact (H1_map_eq_of_homotopy (capInteriorClampHomotopy x d)).symm.trans
    (H1Functor.map_id (TopCat.of (CapSurface x)))

def capInteriorLoop {p : CapSurface x} (gamma : Path p p) :
    Path (capInteriorClamp x d p) (capInteriorClamp x d p) :=
  gamma.map (capInteriorClamp x d).continuous

theorem capInteriorLoop_H1 {p : CapSurface x} (gamma : Path p p) :
    loopClassMap (capInteriorLoop x d gamma)=loopClassMap gamma := by
  rw [capInteriorLoop,←loopClassMap_map,capInteriorClamp_H1,Category.comp_id]

theorem capMembraneDifferenceClass_eq_of_loopClassMap (n : ℕ) (hn : 0<n)
    (e f : CapSlitCoverFiber x d n) {p q : CapSurface x}
    (gamma : Path p p) (eta : Path q q) (h : loopClassMap gamma=loopClassMap eta) :
    capMembraneDifferenceClass x d n hn e f gamma=
      capMembraneDifferenceClass x d n hn e f eta := by
  letI := actualCapBoundary_mono x d n hn
  apply (cancel_mono (actualCapBoundary x d n)).mp
  apply (cancel_mono (curtainOverlapProductH1Iso x d n).hom).mp
  rw [actualCurtainMembrane_boundary_product,actualCurtainMembrane_boundary_product,h]

theorem capInteriorLoop_membraneClass (n : ℕ) (hn : 0<n)
    (e f : CapSlitCoverFiber x d n) {p : CapSurface x} (gamma : Path p p) :
    capMembraneDifferenceClass x d n hn e f (capInteriorLoop x d gamma)=
      capMembraneDifferenceClass x d n hn e f gamma :=
  capMembraneDifferenceClass_eq_of_loopClassMap x d n hn e f _ _
    (capInteriorLoop_H1 x d gamma)

theorem capInteriorClamp_mem_core (p : CapSurface x) :
    capInteriorClamp x d p∈capClampCore x d := capClamp_endpoint_core x d p

theorem capInteriorLoop_mem_core {p : CapSurface x} (gamma : Path p p) (t : I) :
    capInteriorLoop x d gamma t∈capClampCore x d := capInteriorClamp_mem_core x d (gamma t)

theorem capClampCore_interior (p : CapSurface x) (hp : p∈capClampCore x d) :
    boundaryModel.IsInteriorPoint p :=
  curtainTrimBase_closure_interior x d (subset_closure (capClampCore_subset_trim x d hp))

theorem capClampCore_scale_lt_one (p : CapSurface x) (hp : p∈capClampCore x d) :
    capRadialScale x d p<1 := by
  have h:=((sourceCap x d).norm_lt_one_iff p).mpr (capClampCore_interior x d p hp)
  rw [(sourceCap x d).formula] at h
  change ‖capRadialScale x d p • (sourceCapSphereEmbedding x d p:E4)‖<1 at h
  simpa only [SeifertRadialPushIn.norm_smul_sphere _ (capRadialScale_pos x d p)] using h

theorem exists_capInteriorOutwardRadius :
    ∃ r:ℝ,0<r ∧ ∀ p∈capClampCore x d,∀ b:ℝ,‖b‖≤r→capRadialScale x d p+b<1 := by
  let A:=capClampCore x d
  letI : CompactSpace A := isCompact_iff_compactSpace.mp (capClampCore_isClosed x d).isCompact
  let G:Set (A×ℝ):={q|capRadialScale x d q.1.val+q.2<1}
  have hG:IsOpen G:=isOpen_lt
    (((capRadialScale_continuous x d).comp (continuous_subtype_val.comp continuous_fst)).add
      continuous_snd) continuous_const
  obtain ⟨r,hr,hgood⟩:=compact_base_uniform_closed_radius G hG (fun p=>by
    change capRadialScale x d p.val+0<1
    simpa only [add_zero] using capClampCore_scale_lt_one x d p.val p.property)
  exact ⟨r,hr,fun p hp b hb=>hgood ⟨p,hp⟩ b hb⟩

def capInteriorOutwardRadius : ℝ := (exists_capInteriorOutwardRadius x d).choose

theorem capInteriorOutwardRadius_pos : 0<capInteriorOutwardRadius x d :=
  (exists_capInteriorOutwardRadius x d).choose_spec.1

theorem capInteriorOutwardRadius_bound (p : CapSurface x) (hp : p∈capClampCore x d)
    (b : ℝ) (hb : ‖b‖≤capInteriorOutwardRadius x d) : capRadialScale x d p+b<1 :=
  (exists_capInteriorOutwardRadius x d).choose_spec.2 p hp b hb

theorem capInteriorLoop_outward_bound {p : CapSurface x} (gamma : Path p p) (t : I)
    (b : ℝ) (hb : ‖b‖≤capInteriorOutwardRadius x d) :
    capRadialScale x d (capInteriorLoop x d gamma t)+b<1 :=
  capInteriorOutwardRadius_bound x d _ (capInteriorLoop_mem_core x d gamma t) b hb

#print axioms capInteriorLoop_membraneClass
#print axioms exists_capInteriorOutwardRadius
end KnotHolonomy.ContractRevision20261109.SourceCapInteriorMembrane
