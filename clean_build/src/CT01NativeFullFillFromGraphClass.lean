import CT01ActualSeifertPositiveBoundaryFillReceiver
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Manifold
open scoped unitInterval ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01NativeFullFillFromGraphClass
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism
open SourceEndpointContracts SourceActualCapAttachment SourceActualSeifertCap
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryParameter SourceActualCapBoundaryTube
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01OutgoingSameSeamSupportedChain CT01OriginalRetainedSignedSuppliers CT01OriginalClockPrismLocalization
open CT01OriginalSeifertTrimPush CT01OriginalSeifertIntegralBoundarySaturation
open DifferentialGeometry.Topology
open KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Topology.CircleFundamentalGroup
open CT01ActualSeifertPositiveBoundaryFillReceiver

/-- The actual deformation retraction into the genuine bouquet detects zero
for original integral loop classes in the actual compact Seifert carrier. -/
theorem fullClassZeroOfGraphZero (x : TargetSpectralPoint)
    {a : (sourceCapSurface x).core.carrier} (p : Path a a)
    (h : loopClassZ (p.map (surfaceRho x.m (lt_of_lt_of_le (by decide : 0<(2:ℕ)) x.hm)).continuous)=0) :
    loopClassZ p=0 := by
  let hm : 0<x.m := lt_of_lt_of_le (by decide : 0<(2:ℕ)) x.hm
  let E := homotopyEquivHnZLinearEquiv 1 (surfaceGraphEquiv x.m hm)
  apply E.injective
  rw [map_zero]
  exact (loopClassZ_map (surfaceRho x.m hm) p).trans h
#print axioms fullClassZeroOfGraphZero

/-- The chain filled is literally the one positive simplex of this loop, not
an unspecified cycle with some rational multiple of the desired class. -/
theorem integralLoopSimplexFillsOfZero {X : Type} [TopologicalSpace X] {a : X}
    (p : Path a a) (hp : loopClassZ p = 0) :
    ∃ c : (chains X).X 2, (chains X).d 2 1 c = pathChainZ p (ULift.up (1:ℤ)) := by
  let C := chainComplexZ X
  let S := C.sc 1
  let x : C.cycles 1 := loopCycleZ p (ULift.up (1:ℤ))
  let B : LinearMap.ker S.g.hom := S.moduleCatCyclesIso.hom x
  have inv : S.moduleCatCyclesIso.inv B = x := by
    exact ConcreteCategory.congr_hom S.moduleCatCyclesIso.hom_inv_id x
  have hclass : moduleHomologyClass S B=0 := by
    change S.homologyπ (S.moduleCatCyclesIso.inv B) = 0
    rw [inv]
    exact hp
  have hval : B.val = pathChainZ p (ULift.up (1:ℤ)) := by
    have h₁ := ConcreteCategory.congr_hom S.moduleCatCyclesIso_hom_i x
    have h₂ := ConcreteCategory.congr_hom (loopCycleZ_iCycles p) (ULift.up (1:ℤ))
    exact h₁.trans h₂
  obtain ⟨v,hv⟩ := (moduleHomologyClass_eq_zero_iff S B).mp hclass
  have HH : ∃ v : C.X ((ComplexShape.down ℕ).prev 1),
      C.d ((ComplexShape.down ℕ).prev 1) 1 v = pathChainZ p (ULift.up (1:ℤ)) := ⟨v,hv.trans hval⟩
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)] at HH
  exact HH

theorem fullFillOfActualGraphLoopZero (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (h : loopClassZ ((positiveLoop.map (actualFullSeifertBoundary x d).continuous).map
      (surfaceRho x.m (lt_of_lt_of_le (by decide : 0<(2:ℕ)) x.hm)).continuous) = 0) :
    ∃ c : (chains (sourceCapSurface x).core.carrier).X 2,
      (chains (sourceCapSurface x).core.carrier).d 2 1 c = (push (actualFullSeifertBoundary x d)).f 1 originalPositiveCircleChain := by
  let f := actualFullSeifertBoundary x d
  have z := fullClassZeroOfGraphZero x (positiveLoop.map f.continuous) h
  obtain ⟨c,hc⟩ := integralLoopSimplexFillsOfZero (positiveLoop.map f.continuous) z
  have eq := ConcreteCategory.congr_hom (pathChainZ_map f positiveLoop) (ULift.up (1:ℤ))
  exact ⟨c,hc.trans eq.symm⟩

/-- Feed m=1 into the exact r355 trim receiver, with no completed-surface
class or rational-to-integral guess. -/
theorem trimFillOfActualGraphLoopZero (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Geometry d.disk) (t : capAttachmentTimeOpen x d) (ht : t.val < capCollarWidth x d)
    (h : loopClassZ ((positiveLoop.map (actualFullSeifertBoundary x d).continuous).map
      (surfaceRho x.m (lt_of_lt_of_le (by decide : 0<(2:ℕ)) x.hm)).continuous) = 0) :
    ∃ O1 : (chains (outgoingParameterOpen x d)).X 2,
      (chains (outgoingParameterOpen x d)).d 2 1 O1 =
        (push (outgoingSeam x d G t)).f 1 originalPositiveCircleChain := by
  obtain ⟨c,hc⟩ := fullFillOfActualGraphLoopZero x d h
  exact actual_positive_outgoing_trim_fill_of_full_boundary_multiple x d G t ht 1
    (by decide) c (by simpa using hc)
#print axioms integralLoopSimplexFillsOfZero
#print axioms fullFillOfActualGraphLoopZero
#print axioms trimFillOfActualGraphLoopZero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01NativeFullFillFromGraphClass
