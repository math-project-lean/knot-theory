import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08PhysicalClockCapAgreement
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualTrimConnected
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08RetainedScaleDeformation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualOriginalCoreSeed
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08IncomingDiskFill
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualSeifertCap
open Geometry.GP02
open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulus NativeActualSourceInteriorAnnulus
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

private theorem points_in_connected_range {V W : Type} [TopologicalSpace V] [ConnectedSpace V]
    [TopologicalSpace W] (f : C(V,W)) (p q : V) : f q ∈ connectedComponent (f p) := by
  exact (isPreconnected_univ.image f f.continuous.continuousOn).subset_connectedComponent
    (show f p ∈ f '' univ from ⟨p,mem_univ _,rfl⟩) ⟨q,mem_univ _,rfl⟩

private theorem connect_through {W : Type} [TopologicalSpace W] {p q r : W}
    (hq : q ∈ connectedComponent p) (hr : r ∈ connectedComponent q) :
    r ∈ connectedComponent p := by
  rw [←connectedComponent_eq hq] at hr
  exact hr

/-- Every retained point is connected, in the same actual capped Σ, to
each original core point via the actual retained clock deformation and
actual compact annulus. -/
theorem ct08_original_seed_in_every_retained_component
    (seed : PuncturedSource d.disk) (p : originalSurfacePortion x d G) :
    actual_CT08_whole_original_source_to_Sigma x d G seed ∈
      connectedComponent (sigmaCT08RetainedMap x d G p) := by
  let E := actualSourceAnnulusHomeomorph d.disk
  let c := actual_CT08_retained_source_retraction x d G p
  let f := actual_CT08_whole_original_source_to_Sigma x d G
  let m := sigmaCT08RetainedMap x d G
  let H := actual_CT08_retained_scale_deformation x d G
  let L : C(unitInterval,OriginalSigma x d G) :=
    m.comp (H.comp ⟨fun t => (p,t),continuous_const.prodMk continuous_id⟩)
  have l₁ : L 1 = m p := congrArg m (actual_CT08_retained_scale_one x d G p)
  have l₀ : L 0 = f c := by
    change m (H (p,0)) = m (ct08OriginalCoreLift x d G c)
    exact congrArg m (Subtype.ext (actual_CT08_retained_scale_zero x d G p))
  have b₀ := points_in_connected_range L 1 0
  rw [l₁,l₀] at b₀
  letI : ConnectedSpace (ClosedAnnulusTime : Type) := by
    change ConnectedSpace (Icc (0:ℝ) 1)
    exact isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num : (0:ℝ) ≤ 1))
  let F : C(Circle × ClosedAnnulusTime,OriginalSigma x d G) := f.comp E.symm
  have b₁ := points_in_connected_range F (E c) (E seed)
  change f (E.symm (E seed)) ∈ connectedComponent (f (E.symm (E c))) at b₁
  simp only [Homeomorph.symm_apply_apply] at b₁
  exact connect_through b₀ b₁

/-- Any genuine seed of the original core is present in every connected
component of the very same capped Σ. Both connections pass through the
literal physical collar intersections. -/
theorem ct08_original_seed_in_every_Sigma_component (seed : PuncturedSource d.disk)
    (p : OriginalSigma x d G) :
    actual_CT08_whole_original_source_to_Sigma x d G seed ∈ connectedComponent p := by
  have cov := (ct01_actual_sigma_open_cover x d G).2.2.2.2
  have hp : p ∈ ct01ActualRetained x d G ∪ (ct01ActualIncoming x d G ∪ ct01ActualOutgoing x d G) := by
    rw [cov]; trivial
  let t : capAttachmentTimeOpen x d := ⟨capAttachmentWidth x d / 2,
    by linarith [capAttachmentWidth_pos x d],by linarith [capAttachmentWidth_pos x d]⟩
  rcases hp with ⟨p,rfl⟩|⟨p,rfl⟩|⟨p,rfl⟩
  · exact ct08_original_seed_in_every_retained_component x d G seed p
  · let i := sigmaCT08IncomingMap x d G
    let a := (ct08IncomingAttachingCircle x d G t) 1
    let L := actual_CT08_retained_clock_homotopy x d G false t (1,1)
    letI : ConnectedSpace (physicalIncomingDisk : Type) := by
      change ConnectedSpace (Metric.ball (0:EuclideanSpace ℝ (Fin 2)) 1)
      exact isConnected_iff_connectedSpace.mp ((convex_ball (0:EuclideanSpace ℝ (Fin 2)) 1).isConnected
        ⟨0,Metric.mem_ball_self (by norm_num)⟩)
    have h := points_in_connected_range i p a
    have e : sigmaCT08RetainedMap x d G L = i a :=
      actual_CT08_retained_clock_incoming_attachment x d G 1 t
    rw [←e] at h
    exact connect_through h (ct08_original_seed_in_every_retained_component x d G seed L)
  · let o := sigmaCT08OutgoingMap x d G
    let a := (ct08OutgoingAttachingCircle x d G t) 1
    let L := actual_CT08_retained_clock_homotopy x d G true t (1,1)
    letI : ConnectedSpace ((sourceCapSurface x).core.carrier) := (sourceCapSurface x).core.connected
    obtain ⟨R,hp,ha⟩ := ct08_two_trim_points_in_actual_connected_image x d p a
    have h := points_in_connected_range (o.comp R) p.val a.val
    change o (R a.val) ∈ connectedComponent (o (R p.val)) at h
    rw [hp,ha] at h
    have e : sigmaCT08RetainedMap x d G L = o a :=
      actual_CT08_retained_clock_outgoing_attachment x d G 1 t
    rw [←e] at h
    exact connect_through h (ct08_original_seed_in_every_retained_component x d G seed L)

#print axioms ct08_original_seed_in_every_retained_component
#print axioms ct08_original_seed_in_every_Sigma_component
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
