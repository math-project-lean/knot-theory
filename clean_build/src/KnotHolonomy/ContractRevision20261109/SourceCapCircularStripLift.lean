import KnotHolonomy.ContractRevision20261109.SourceCapInwardAngularSlit
import KnotHolonomy.ContractRevision20261109.SourceCapClockwiseDeck
import KnotHolonomy.ContractRevision20261109.SourcePathHalfMonodromy

/-! The actual outward smooth semicircle, lifted from the original chosen
slit sheet. The return semicircle is lifted within the same original slit.
The exact whole-circle monodromy then determines the terminal sheet. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapCircularStripLift
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Topology.CircleFundamentalGroup
open SourceEndpointContracts SourceActualSeifertCap SourceCapAngularNormalBox
open SourceActualCapCyclicCover SourceActualCapSlitSheets SourceActualCapSlitContraction
open SourceCapFiniteAngularCircle SourceCapCircularParameters SourceCapInwardAngularSlit
open SourceCapClockwiseDeck SourcePathHalfMonodromy

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)

def capClockwiseCircle (p : CapInteriorCore x d) : C(Circle,SourceCapComplement x d) :=
  (capFiniteAngularCircle x d p a ha haw).comp clockwiseCircle

def capCircularPath (p : CapInteriorCore x d) :
    Path (capClockwiseCircle x d a ha haw p 1) (capClockwiseCircle x d a ha haw p 1) :=
  positiveLoop.map (capClockwiseCircle x d a ha haw p).continuous

theorem capCircularPath_outward (s : I) (p : CapInteriorCore x d) :
    capCircularOutwardStrip x d a ha haw (s,p)=pathFirstHalf (capCircularPath x d a ha haw p) s := rfl

theorem capCircularPath_inward (s : I) (p : CapInteriorCore x d) :
    sourceCapSlitInclusion x d (capCircularInwardSlit x d a ha haw (s,p))=
      pathSecondHalf (capCircularPath x d a ha haw p) s := rfl

def capCircularStartSlit : C(CapInteriorCore x d,SourceCapSlit x d) :=
  (capCircularInwardSlit x d a ha haw).comp
    ⟨fun p=>((1:I),p),continuous_const.prodMk continuous_id⟩

def capCircularEndSlit : C(CapInteriorCore x d,SourceCapSlit x d) :=
  (capCircularInwardSlit x d a ha haw).comp
    ⟨fun p=>((0:I),p),continuous_const.prodMk continuous_id⟩

theorem capCircularStartSlit_projection (p : CapInteriorCore x d) :
    sourceCapSlitInclusion x d (capCircularStartSlit x d a ha haw p)=
      capClockwiseCircle x d a ha haw p 1 :=
  (capCircularPath_inward x d a ha haw 1 p).trans (pathSecondHalf (capCircularPath x d a ha haw p)).target

theorem capCircularEndSlit_projection (p : CapInteriorCore x d) :
    sourceCapSlitInclusion x d (capCircularEndSlit x d a ha haw p)=
      capCircularPath x d a ha haw p halfPoint :=
  (capCircularPath_inward x d a ha haw 0 p).trans (pathSecondHalf (capCircularPath x d a ha haw p)).source

variable (n : ℕ) (e : CapSlitCoverFiber x d n)

def capCircularStripInitial : C(CapInteriorCore x d,CapCyclicComplementCover x d n) :=
  (capSlitSheet x d n e).comp (capCircularStartSlit x d a ha haw)

theorem capCircularStripInitial_projection (p : CapInteriorCore x d) :
    capCircularOutwardStrip x d a ha haw (0,p)=
      capCyclicCoverProjection x d n (capCircularStripInitial x d a ha haw n e p) := by
  rw [capCircularPath_outward,(pathFirstHalf (capCircularPath x d a ha haw p)).source]
  exact (capCircularStartSlit_projection x d a ha haw p).symm.trans
    (congrFun (capSlitSheet_projection x d n e) (capCircularStartSlit x d a ha haw p)).symm

def capCircularStripLift : C(I×CapInteriorCore x d,CapCyclicComplementCover x d n) :=
  (capCyclicCoverProjection_isCovering x d n).liftHomotopy
    (capCircularOutwardStrip x d a ha haw) (capCircularStripInitial x d a ha haw n e)
    (capCircularStripInitial_projection x d a ha haw n e)

theorem capCircularStripLift_projection (q : I×CapInteriorCore x d) :
    capCyclicCoverProjection x d n (capCircularStripLift x d a ha haw n e q)=
      capCircularOutwardStrip x d a ha haw q :=
  congr_fun ((capCyclicCoverProjection_isCovering x d n).liftHomotopy_lifts
    (capCircularOutwardStrip x d a ha haw) (capCircularStripInitial x d a ha haw n e)
    (capCircularStripInitial_projection x d a ha haw n e)) q

theorem capCircularStripLift_zero (p : CapInteriorCore x d) :
    capCircularStripLift x d a ha haw n e (0,p)=capCircularStripInitial x d a ha haw n e p :=
  (capCyclicCoverProjection_isCovering x d n).liftHomotopy_zero
    (capCircularOutwardStrip x d a ha haw) (capCircularStripInitial x d a ha haw n e)
    (capCircularStripInitial_projection x d a ha haw n e) p

def capCircularStartFiber (p : CapInteriorCore x d) :
    capCyclicCoverProjection x d n ⁻¹' {capClockwiseCircle x d a ha haw p 1} :=
  ⟨capSlitSheet x d n e (capCircularStartSlit x d a ha haw p),
    (congrFun (capSlitSheet_projection x d n e) _).trans
      (capCircularStartSlit_projection x d a ha haw p)⟩

def capCircularEndSheetFiber (p : CapInteriorCore x d) :
    capCyclicCoverProjection x d n ⁻¹' {capCircularPath x d a ha haw p halfPoint} :=
  ⟨capSlitSheet x d n e (capCircularEndSlit x d a ha haw p),
    (congrFun (capSlitSheet_projection x d n e) _).trans
      (capCircularEndSlit_projection x d a ha haw p)⟩

def capCircularLiftEndpointFiber (p : CapInteriorCore x d) :
    capCyclicCoverProjection x d n ⁻¹' {capCircularPath x d a ha haw p halfPoint} :=
  ⟨capCircularStripLift x d a ha haw n e (1,p),
    (capCircularStripLift_projection x d a ha haw n e (1,p)).trans
      ((capCircularPath_outward x d a ha haw 1 p).trans
        (pathFirstHalf (capCircularPath x d a ha haw p)).target)⟩

theorem capCircularLiftEndpoint_monodromy (p : CapInteriorCore x d) :
    (capCyclicCoverProjection_isCovering x d n).monodromy
      (Path.Homotopic.Quotient.mk (pathFirstHalf (capCircularPath x d a ha haw p)))
      (capCircularStartFiber x d a ha haw n e p)=capCircularLiftEndpointFiber x d a ha haw n e p := by
  let F : C(I,CapCyclicComplementCover x d n) :=
    (capCircularStripLift x d a ha haw n e).comp
      ⟨fun s=>(s,p),continuous_id.prodMk continuous_const⟩
  apply monodromy_eq_of_continuous_lift (capCyclicCoverProjection_isCovering x d n)
    (pathFirstHalf (capCircularPath x d a ha haw p)) F
  · intro s
    exact (capCircularStripLift_projection x d a ha haw n e (s,p)).trans
      (capCircularPath_outward x d a ha haw s p)
  · exact capCircularStripLift_zero x d a ha haw n e p
  · rfl

theorem capCircularInner_monodromy (p : CapInteriorCore x d) :
    (capCyclicCoverProjection_isCovering x d n).monodromy
      (Path.Homotopic.Quotient.mk (pathSecondHalf (capCircularPath x d a ha haw p)))
      (capCircularEndSheetFiber x d a ha haw n e p)=capCircularStartFiber x d a ha haw n e p := by
  let F : C(I,CapCyclicComplementCover x d n) :=
    (capSlitSheet x d n e).comp ((capCircularInwardSlit x d a ha haw).comp
      ⟨fun s=>(s,p),continuous_id.prodMk continuous_const⟩)
  apply monodromy_eq_of_continuous_lift (capCyclicCoverProjection_isCovering x d n)
    (pathSecondHalf (capCircularPath x d a ha haw p)) F
  · intro s
    exact (congrFun (capSlitSheet_projection x d n e)
      (capCircularInwardSlit x d a ha haw (s,p))).trans
        (capCircularPath_inward x d a ha haw s p)
  · rfl
  · rfl

theorem capCircularWhole_monodromy (p : CapInteriorCore x d) :
    (capCyclicCoverProjection_isCovering x d n).monodromy
      (Path.Homotopic.Quotient.mk (capCircularPath x d a ha haw p))
      (capCircularStartFiber x d a ha haw n e p)=
        capCircularStartFiber x d a ha haw n (capClockwiseSlitIndex x d n e) p := by
  apply Subtype.ext
  have h:=capClockwiseDeck_monodromy x d n (capCircularStartFiber x d a ha haw n e p)
    (FundamentalGroup.map (capClockwiseCircle x d a ha haw p) 1 positiveClass)
    (capFiniteClockwiseCircle_linking x d p a ha haw)
  exact h.trans (capClockwiseDeck_slitSheet x d n e (capCircularStartSlit x d a ha haw p))

theorem capCircularStripLift_one (p : CapInteriorCore x d) :
    capCircularStripLift x d a ha haw n e (1,p)=
      capSlitSheet x d n (capClockwiseSlitIndex x d n e) (capCircularEndSlit x d a ha haw p) := by
  have hh:=monodromy_path_halves (capCyclicCoverProjection_isCovering x d n)
    (capCircularPath x d a ha haw p) (capCircularStartFiber x d a ha haw n e p)
  rw [capCircularLiftEndpoint_monodromy,capCircularWhole_monodromy] at hh
  have hi:=capCircularInner_monodromy x d a ha haw n (capClockwiseSlitIndex x d n e) p
  have he:=monodromy_injective (capCyclicCoverProjection_isCovering x d n)
    (Path.Homotopic.Quotient.mk (pathSecondHalf (capCircularPath x d a ha haw p))) (hh.trans hi.symm)
  exact congrArg Subtype.val he

#print axioms capCircularStripLift_projection
#print axioms capCircularWhole_monodromy
#print axioms capCircularStripLift_one
end KnotHolonomy.ContractRevision20261109.SourceCapCircularStripLift
