import P043NativeLocalTensorDescent
import P043InitialFibreInstances

/-! A continuous base weight and actual dense tangent readback determine
the whole full-native family, including every branch axis. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeCoreDenseWeight
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates P043NativeLocalTensorDescent
private theorem weighted_continuousOn {X W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : X→ℝ} {b : X→W} {U : Set X}
    (ha : ContinuousOn a U) (hb : ContinuousOn b U) :
    ContinuousOn (fun y=>a y • b y) U := ha.smul hb

universe u v w a
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ} [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type a} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m q : ℕ} {ι : Type v}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (O : Set M)
  (dense : ∀(i : ι) (U : Set (NativeE m)),IsOpen U→U⊆(C i).target→
    U⊆closure (U∩regularSet I C O i))
  (s t : OrderedCore x d S hS hAb anchor I C covers q)
  (f : M→ℝ) (hf : Continuous f)
  (he : ∀p∈O,tangent x d S hS hAb anchor I C covers t p=
    f p • tangent x d S hS hAb anchor I C covers s p)
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor

include dense hf he in
theorem chart_read (i : ι) (z : NativeE m) (hz : z∈(C i).target) :
    t.val i z=f ((C i).symm z) • s.val i z := by
  have hread : EqOn (t.val i) (fun y=>f ((C i).symm y) • s.val i y)
      ((C i).target∩regularSet I C O i) := by
    intro y hy
    apply ContinuousMultilinearMap.ext
    intro v
    rw [←tangent_chart x d S hS hAb anchor I C covers t i y hy.1,
      he ((C i).symm y) hy.2.2,ContinuousMultilinearMap.smul_apply,
      tangent_chart x d S hS hAb anchor I C covers s i y hy.1]
    rfl
  exact hread.of_subset_closure (NativeCompactCore.core_smooth t i).continuousOn
    (weighted_continuousOn (W:=NativeOrdered m q V)
      (hf.comp_continuousOn (C i).symm.toOpenPartialHomeomorph.continuousOn)
      (NativeCompactCore.core_smooth s i).continuousOn)
    inter_subset_left (dense i (C i).target (C i).open_target (Subset.refl _)) hz

include dense hf he in
theorem tangent_read (p : M) :
    tangent x d S hS hAb anchor I C covers t p=
      f p • tangent x d S hS hAb anchor I C covers s p := by
  obtain ⟨i,hi⟩ := covers p
  apply ContinuousMultilinearMap.ext
  intro v
  let v' : Fin q→NativeE m := fun k=>
    (mfderiv I 𝓘(ℝ,NativeE m) (C i) p : E→L[ℝ]NativeE m) (v k)
  have ht := tangent_at_chart x d S hS hAb anchor I C covers t i p hi v
  have hs := tangent_at_chart x d S hS hAb anchor I C covers s i p hi v
  have hc := congrArg (fun a : NativeOrdered m q V=>a v')
    (chart_read x d S hS hAb anchor I C covers O dense s t f hf he
      i (C i p) ((C i).map_source hi))
  have hp := congrArg f ((C i).left_inv hi)
  exact ht.trans (hc.trans ((congrArg (fun a : ℝ=>a • s.val i (C i p) v') hp).trans
    (congrArg (fun a : V=>f p • a) hs.symm)))

#print axioms chart_read
#print axioms tangent_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeCoreDenseWeight
