import KnotHolonomy.ContractRevision20261109.SourceCapFilledDeckPeriod
import KnotHolonomy.ContractRevision20261109.SourceActualDeckCharacter

/-! On the SAME full native cap, combine the ACTUAL positive cap deck
map with the retained ORIGINAL real adjoint isotropy. Every original
chart gives exactly the same action. The resulting full-cap product
action is smooth, isometric in the fibres, and has the original period n.
This is concrete equivariant product data; the boundary physical gauge,
its full-axis extension, and the closed operator are not inferred here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261110.SourceActualCapOriginalFiberAction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapFullDiskTransition
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFilledDeckSmooth
open SourceCapFilledDeckPeriod SourceActualDeckCharacter SourceCliffordTrace

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  {omega : ℝ} (S : ASDSetup.Raw.{u} d.disk n omega)

/-- A literal point of the original outgoing surface at circle 1/time 2.
It is only an index for the already selected original atlas. -/
def originalOutgoingFiberChart : OrbifoldChart S.bundle n omega :=
  S.atlas.charts (Completion.outerSurfaceEnd d.disk (1,⟨2,by norm_num⟩))

def originalCapIsotropy (k : ℤ) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  (originalOutgoingFiberChart x d n S).isotropy k

theorem originalCapEll_same (s : Completion.Surface d.disk) :
    (S.atlas.charts s).ell=(originalOutgoingFiberChart x d n S).ell :=
  Nat.cast_injective ((S.atlas.charts s).original_cover_integrality.symm.trans
    (originalOutgoingFiberChart x d n S).original_cover_integrality)

/-- The index choice does not alter any original chart's actual action,
including nonprimitive and order-two root characters. -/
theorem originalCapIsotropy_same (s : Completion.Surface d.disk) (k : ℤ) :
    originalCapIsotropy x d n S k=(S.atlas.charts s).isotropy k := by
  apply LinearIsometryEquiv.ext
  intro a
  apply nativeRootCoordinates_injective
  change nativeRootCoordinates ((originalOutgoingFiberChart x d n S).isotropy k a)=_
  rw [actual_isotropy_root_action,actual_isotropy_root_action,originalCapEll_same x d n S s]

def capOriginalPositiveDeck (p : CapFilledCarrier x d n × AdjointModel) :
    CapFilledCarrier x d n × AdjointModel :=
  (capFilledPositiveDeck x d n p.1,originalCapIsotropy x d n S 1 p.2)

theorem capOriginalPositiveDeck_base (p : CapFilledCarrier x d n × AdjointModel) :
    capBranchedProjection x d n (capOriginalPositiveDeck x d n S p).1=
      capBranchedProjection x d n p.1 :=
  capFilledPositiveDeck_projection x d n p.1

theorem capOriginalPositiveDeck_fiber_norm (p : CapFilledCarrier x d n × AdjointModel) :
    ‖(capOriginalPositiveDeck x d n S p).2‖=‖p.2‖ :=
  (originalCapIsotropy x d n S 1).norm_map p.2

theorem capOriginalPositiveDeck_iterate (m : ℕ) (p : CapFilledCarrier x d n × AdjointModel) :
    (capOriginalPositiveDeck x d n S)^[m] p=
      ((capFilledPositiveDeck x d n)^[m] p.1,originalCapIsotropy x d n S (m : ℤ) p.2) := by
  induction m with
  | zero =>
      change p=(p.1,(originalOutgoingFiberChart x d n S).isotropy 0 p.2)
      rw [(originalOutgoingFiberChart x d n S).isotropy_zero]
      rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply',ih]
      apply Prod.ext
      · exact (Function.iterate_succ_apply' (capFilledPositiveDeck x d n) m p.1).symm
      · change (originalOutgoingFiberChart x d n S).isotropy 1
          ((originalOutgoingFiberChart x d n S).isotropy (m : ℤ) p.2)=
          (originalOutgoingFiberChart x d n S).isotropy (m+1 : ℤ) p.2
        rw [←(originalOutgoingFiberChart x d n S).isotropy_add]
        rw [add_comm]

theorem capOriginalPositiveDeck_period (p : CapFilledCarrier x d n × AdjointModel) :
    (capOriginalPositiveDeck x d n S)^[n] p=p := by
  rw [capOriginalPositiveDeck_iterate]
  change ((capFilledPositiveDeck x d n)^[n] p.1,
    (originalOutgoingFiberChart x d n S).isotropy (n : ℤ) p.2)=p
  rw [capFilledPositiveDeck_iterate_period,(originalOutgoingFiberChart x d n S).isotropy_order]

theorem capOriginalPositiveDeck_smooth (hn : 0<n) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,AdjointModel))
      ((𝓡∂ 4).prod 𝓘(ℝ,AdjointModel)) ∞ (capOriginalPositiveDeck x d n S) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hf : ContMDiff 𝓘(ℝ,AdjointModel) 𝓘(ℝ,AdjointModel) ∞
      (originalCapIsotropy x d n S 1) :=
    (originalCapIsotropy x d n S 1).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff
  exact ((capFilledPositiveDeck_smooth x d n hn).comp contMDiff_fst).prodMk
    (hf.comp contMDiff_snd)

theorem capOriginalPositiveDeck_root_action (p : CapFilledCarrier x d n × AdjointModel) :
    nativeRootCoordinates (capOriginalPositiveDeck x d n S p).2=
      (rootDeck (2*(originalOutgoingFiberChart x d n S).ell) (angle n 1)).mulVec
        (nativeRootCoordinates p.2) :=
  actual_isotropy_root_action S.bundle (originalOutgoingFiberChart x d n S) 1 p.2

#print axioms originalCapIsotropy_same
#print axioms capOriginalPositiveDeck_period
#print axioms capOriginalPositiveDeck_smooth
#print axioms capOriginalPositiveDeck_root_action
end KnotHolonomy.ContractRevision20261110.SourceActualCapOriginalFiberAction
