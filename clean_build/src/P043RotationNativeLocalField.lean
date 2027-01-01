import P043RotationNativeSmooth
import P043RotationNativeSigned

/-! Local full-tensor readback of an actual auxiliary core through a genuine
partial native chart.  This extends the checked global-chart readback to
the actual outgoing cap parameter without postulating a global Euclidean
coordinate for the outgoing auxiliary manifold. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeLocalField
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037MetricGluing NativeInvariantSmoothing
open P043RotationNativeCoordinates

universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M, ∃ i, p ∈ (C i).source)
  {q : ℕ} (s : OrderedCore x d S hS hAb anchor I C covers q)
  (F : PartialDiffeomorph 𝓘(ℝ,NativeE m) I (NativeE m) M ∞)

local notation "V" => InitialFibre x d S hS hAb anchor

def localField (z : NativeE m) : NativeOrdered m q V :=
  (tangent x d S hS hAb anchor I C covers s (F z)).compContinuousLinearMap
    (fun _ => mfderiv 𝓘(ℝ,NativeE m) I F z)

def chart (i : ι) := F.trans (C i)

theorem localField_chart (i : ι) (z : NativeE m)
    (hz : z ∈ (chart I C F i).source) (v : Fin q → NativeE m) :
    localField x d S hS hAb anchor I C covers s F z v =
      s.val i (chart I C F i z) (fun j => fderiv ℝ (chart I C F i) z (v j)) := by
  have h := tangent_at_chart x d S hS hAb anchor I C covers s i (F z) hz.2
    (fun j => mfderiv 𝓘(ℝ,NativeE m) I F z (v j))
  have hd := mfderiv_comp z ((C i).mdifferentiableAt (by simp) hz.2)
    (F.mdifferentiableAt (by simp) hz.1)
  change (mfderiv 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m) (chart I C F i) z :
    NativeE m →L[ℝ] NativeE m) = _ at hd
  rw [mfderiv_eq_fderiv] at hd
  change fderiv ℝ (chart I C F i) z =
    (mfderiv I 𝓘(ℝ,NativeE m) (C i) (F z)).comp
      (mfderiv 𝓘(ℝ,NativeE m) I F z) at hd
  erw [hd]
  exact h

theorem localField_smooth :
    ContDiffOn ℝ ∞ (localField x d S hS hAb anchor I C covers s F) F.source := by
  intro z hz
  obtain ⟨i,hi⟩ := covers (F z)
  let e := chart I C F i
  have hez : z ∈ e.source := ⟨hz,hi⟩
  have he : ContDiffOn ℝ ∞ e e.source := e.contMDiffOn_toFun.contDiffOn
  have hread : ContDiffOn ℝ ∞ (fun y => s.val i (e y)) e.source :=
    (NativeCompactCore.core_smooth s i).comp he (fun y hy => (C i).map_source hy.2)
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ e) e.source := by
    intro y hy
    exact ((he.contDiffAt (e.open_source.mem_nhds hy)).fderiv_right (by simp)).contDiffWithinAt
  have hp : ContDiffOn ℝ ∞
      (fun y => (s.val i (e y)).compContinuousLinearMap (fun _ => fderiv ℝ e y)) e.source :=
    orderedPullback_smooth m q V e.source (fun y => s.val i (e y)) (fderiv ℝ e) hread hd
  apply ContDiffAt.contDiffWithinAt
  apply (hp.contDiffAt (e.open_source.mem_nhds hez)).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hez] with y hy
  apply ContinuousMultilinearMap.ext
  intro v
  exact localField_chart x d S hS hAb anchor I C covers s F i y hy v

variable (D26 : GG26Data x d S hS hAb anchor)
  (base : ZMod n → Diffeomorph I I M M ∞)
  (hs : OrderedSigned x d S hS hAb anchor D26 I C covers base s)

include hs in
theorem localField_signed_germ
    (G : PartialDiffeomorph 𝓘(ℝ,NativeE m) I (NativeE m) M ∞)
    (sigma : NativeE m → NativeE m) (k : ZMod n) (z : NativeE m)
    (hzF : z ∈ F.source) (hzG : sigma z ∈ G.source)
    (hσ : ContDiffAt ℝ ∞ sigma z)
    (hgerm : (fun y => G (sigma y)) =ᶠ[𝓝 z] (fun y => base k (F y)))
    (v : Fin q → NativeE m) :
    localField x d S hS hAb anchor I C covers s G (sigma z)
        (fun j => fderiv ℝ sigma z (v j)) =
      signedTransport x d S hS hAb anchor D26 k
        (localField x d S hS hAb anchor I C covers s F z v) := by
  have hgerm' : (G ∘ sigma) =ᶠ[𝓝 z] (base k ∘ F) := hgerm
  have hd := hgerm'.mfderiv_eq (I := 𝓘(ℝ,NativeE m)) (I' := I)
  rw [mfderiv_comp z (G.mdifferentiableAt (by simp) hzG)
      (hσ.contMDiffAt.mdifferentiableAt (by simp)),
    mfderiv_comp z ((base k).contMDiff.mdifferentiable (by simp) (F z))
      (F.mdifferentiableAt (by simp) hzF), mfderiv_eq_fderiv] at hd
  change (mfderiv 𝓘(ℝ,NativeE m) I G (sigma z)).comp (fderiv ℝ sigma z) =
    (mfderiv I I (base k) (F z)).comp (mfderiv 𝓘(ℝ,NativeE m) I F z) at hd
  have hv : (fun j => mfderiv 𝓘(ℝ,NativeE m) I G (sigma z) (fderiv ℝ sigma z (v j))) =
      (fun j => mfderiv I I (base k) (F z) (mfderiv 𝓘(ℝ,NativeE m) I F z (v j))) := by
    funext j
    exact congrArg (fun D => D (v j)) hd
  change tangent x d S hS hAb anchor I C covers s (G (sigma z))
    (fun j => mfderiv 𝓘(ℝ,NativeE m) I G (sigma z) (fderiv ℝ sigma z (v j))) = _
  have hpoint : G (sigma z) = base k (F z) := hgerm.self_of_nhds
  erw [hv, hpoint]
  exact tangent_signed x d S hS hAb anchor D26 I C covers base s hs k (F z)
    (fun j => mfderiv 𝓘(ℝ,NativeE m) I F z (v j))

#print axioms localField_smooth
#print axioms localField_signed_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeLocalField
end
