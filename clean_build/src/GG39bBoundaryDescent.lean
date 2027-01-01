import GG39bActualInvariantBoundary
import P026GG28CapAssociatedFibre

/-! Actual descent of invariant native boundary scalars. Surjectivity and
finite fibres are proved for the original boundary projections, so the
coarse values below have exact native readback, including fixed-axis points. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1800000
open Set Function Filter Topology Metric
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bBoundaryDescent
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapProjectionMatchingNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001
open Geometry Geometry.GG41Original GG39bActualDeck
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
def descend (π : Y→X) (hπ : Surjective π) (f : Y→ℝ) : X→ℝ := f ∘ surjInv hπ

theorem descend_readback (π : Y→X) (hπ : Surjective π) (f : Y→ℝ)
    (hf : ∀a b,π a=π b→f a=f b) (y : Y) : descend π hπ f (π y)=f y :=
  hf _ y (surjInv_eq hπ (π y))
theorem descend_continuous (π : Y→X) (hπ : IsQuotientMap π) (f : Y→ℝ)
    (hf : ∀a b,π a=π b→f a=f b) (hc : Continuous f) :
    Continuous (descend π hπ.surjective f) := by
  apply hπ.continuous_iff.mpr
  convert hc using 1
  exact funext (descend_readback π hπ.surjective f hf)

theorem invariant_iterate (T : Y→Y) (f : Y→ℝ) (hf : ∀y,f (T y)=f y) (k : ℕ) (y : Y) :
    f (T^[k] y)=f y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',hf,ih]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
def outgoingProjection (y : OutgoingBoundary x d n) : UnitS3 := y.val.2
theorem outgoingProjection_surjective : Surjective (outgoingProjection x d n) := by
  intro y
  let b : ClosedBall4 := ⟨y.val,by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (mem_sphere_zero_iff_norm.mp y.property).le⟩
  obtain ⟨a,ha⟩ := capBranchedProjection_surjective x d n b
  exact ⟨⟨(a,y),congrArg Subtype.val ha⟩,rfl⟩
theorem outgoingProjection_continuous : Continuous (outgoingProjection x d n) :=
  continuous_snd.comp continuous_subtype_val

theorem outgoingProjection_fibre (p q : OutgoingBoundary x d n)
    (h : outgoingProjection x d n p=outgoingProjection x d n q) :
    ∃k : ℕ,(outgoingPositive x d n hn)^[k] q=p := by
  have hp : capBranchedProjection x d n p.val.1=capBranchedProjection x d n q.val.1 := by
    apply Subtype.ext
    exact p.property.trans ((congrArg Subtype.val h).trans q.property.symm)
  obtain ⟨k,hk⟩ := (GG02.originalFullCapProjection_fiber_iff_orbit x d n hn _ _).mp hp
  refine ⟨k.val,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact (outgoingPositive_iterate_cap x d n hn k.val q).trans hk.symm
  · exact (outgoingPositive_iterate_base x d n hn k.val q).trans h.symm

include hn in
theorem outgoingProjection_quotient : IsQuotientMap (outgoingProjection x d n) := by
  letI := GG39bActualBoundary.outgoingCompact x d n hn
  exact IsQuotientMap.of_surjective_continuous (outgoingProjection_surjective x d n)
    (outgoingProjection_continuous x d n)


include hn in
theorem incomingProjection_fibre (p q : IncomingBoundary)
    (h : incomingNativeSphereMap n p=incomingNativeSphereMap n q) :
    ∃k : ℕ,(incomingPositive n)^[k] q=p := by
  have hb : incomingNativeBallMap n (incomingSphereIntoBall p)=
      incomingNativeBallMap n (incomingSphereIntoBall q) := by
    apply Subtype.ext
    change incomingNativeCover n ((1/2 : ℝ) • p.val)=incomingNativeCover n ((1/2 : ℝ) • q.val)
    rw [incomingNativeCover_nonneg_smul n _ (by norm_num),incomingNativeCover_nonneg_smul n _ (by norm_num)]
    exact congrArg (fun v : E4 => (1/2 : ℝ) • v) (congrArg Subtype.val h)
  obtain ⟨k,hk⟩ := P026GG28CapAssociated.incomingAction_fibre n hn (incomingSphereIntoBall q) (incomingSphereIntoBall p) hb
  refine ⟨k.val,?_⟩
  apply incomingSphereIntoBall_injective
  rw [incomingSphereIntoBall_iterate,incomingMetricDeck_iterate]
  exact hk

#print P026GG28CapAssociated.incomingAction
#print GG02.Incoming809.actual958Ambient
#print axioms incomingProjection_fibre
#print axioms outgoingProjection_fibre
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bBoundaryDescent
