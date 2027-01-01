import P043RotationNativeSmooth

/-! Smooth local coordinate readings of a genuine native core through
an arbitrary actual partial diffeomorphism. No cutoff or global support
assumption is needed for this local statement. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeCoreLocalReading
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates NativeInvariantSmoothing
universe u v w a
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ} [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type a} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m r : ℕ} {ι : Type v}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (cv : ∀p : M,∃i,p∈(C i).source)
  (s : OrderedCore x d S hS hAb anchor I C cv r)
  (F : PartialDiffeomorph 𝓘(ℝ,NativeE m) I (NativeE m) M ∞)
local notation "V" => InitialFibre x d S hS hAb anchor

def field (z : NativeE m) : NativeOrdered m r V :=
  (tangent x d S hS hAb anchor I C cv s (F z)).compContinuousLinearMap
    (fun _=>mfderiv 𝓘(ℝ,NativeE m) I F z)

theorem field_chart (i : ι) (z : NativeE m) (hz : z∈(F.trans (C i)).source)
    (v : Fin r→NativeE m) :
    field x d S hS hAb anchor I C cv s F z v=
      s.val i (F.trans (C i) z) (fun a=>fderiv ℝ (F.trans (C i)) z (v a)) := by
  have hd := mfderiv_comp z ((C i).mdifferentiableAt (by simp) hz.2)
    (F.mdifferentiableAt (by simp) hz.1)
  change (mfderiv 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m) (F.trans (C i)) z :
    NativeE m→L[ℝ]NativeE m)=_ at hd
  rw [mfderiv_eq_fderiv] at hd
  change fderiv ℝ (F.trans (C i)) z =
    (mfderiv I 𝓘(ℝ,NativeE m) (C i) (F z)).comp
      (mfderiv 𝓘(ℝ,NativeE m) I F z) at hd
  rw [hd]
  exact tangent_at_chart x d S hS hAb anchor I C cv s i (F z) hz.2
    (fun a=>mfderiv 𝓘(ℝ,NativeE m) I F z (v a))

theorem field_smooth : ContDiffOn ℝ ∞ (field x d S hS hAb anchor I C cv s F) F.source := by
  intro z hz
  obtain ⟨i,hi⟩ := cv (F z)
  let e := F.trans (C i)
  have he : z∈e.source := ⟨hz,hi⟩
  have heS : ContDiffOn ℝ ∞ e e.source := e.contMDiffOn_toFun.contDiffOn
  have hs : ContDiffOn ℝ ∞ (fun y=>s.val i (e y)) e.source :=
    (NativeCompactCore.core_smooth s i).comp heS (fun y hy=>(C i).map_source hy.2)
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ e) e.source := by
    intro y hy
    exact ((heS.contDiffAt (e.open_source.mem_nhds hy)).fderiv_right (by simp)).contDiffWithinAt
  have hp := orderedPullback_smooth m r V e.source (fun y=>s.val i (e y)) (fderiv ℝ e) hs hd
  apply ContDiffAt.contDiffWithinAt
  apply (hp.contDiffAt (e.open_source.mem_nhds he)).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds he] with y hy
  apply ContinuousMultilinearMap.ext
  intro v
  exact field_chart x d S hS hAb anchor I C cv s F i y hy v

#print axioms field_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeCoreLocalReading
