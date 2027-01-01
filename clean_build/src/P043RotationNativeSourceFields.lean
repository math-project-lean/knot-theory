import P043RotationNativeLocalField
import P026FullModelPieces
import P043RankOneMap
import P043InitialFibreInstances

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
set_option maxHeartbeats 160000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeSourceFields
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG26CanonicalFibre
open P037OriginalFlat P037NativeAtlas P037MetricGluing NativeInvariantSmoothing
open P043RotationNativeCoordinates P043RotationNativeLocalField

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
  (F : PartialDiffeomorph 𝓘(ℝ,NativeE m) I (NativeE m) M ∞)

local notation "V" => InitialFibre x d S hS hAb anchor


local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "frame" => initialFrame S hS hAb anchor

def ordered {q : ℕ} (s : OrderedCore x d S hS hAb anchor I C covers q)
    (z : NativeE m) : NativeOrdered m q AdjointModel :=
  (frame).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    (localField x d S hS hAb anchor I C covers s F z)

theorem ordered_apply {q : ℕ} (s : OrderedCore x d S hS hAb anchor I C covers q)
    (z : NativeE m) (v : Fin q→NativeE m) :
    ordered x d S hS hAb anchor I C covers F s z v =
      (frame).symm (localField x d S hS hAb anchor I C covers s F z v) := rfl

theorem ordered_smooth {q : ℕ} (s : OrderedCore x d S hS hAb anchor I C covers q) :
    ContDiffOn ℝ ∞ (ordered x d S hS hAb anchor I C covers F s) F.source := by
  let post : NativeOrdered m q V →L[ℝ] NativeOrdered m q AdjointModel :=
    ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin q=>NativeE m) V AdjointModel
      (frame).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact post.contDiff.comp_contDiffOn (localField_smooth x d S hS hAb anchor I C covers s F)

def one (s : OrderedCore x d S hS hAb anchor I C covers 1) (z : NativeE m) :
    NativeE m→L[ℝ]AdjointModel :=
  P043RankOneMap.map (frame).symm.toContinuousLinearEquiv.toContinuousLinearMap
    (localField x d S hS hAb anchor I C covers s F z)

theorem one_apply (s : OrderedCore x d S hS hAb anchor I C covers 1)
    (z v : NativeE m) :
    one x d S hS hAb anchor I C covers F s z v =
      (frame).symm (localField x d S hS hAb anchor I C covers s F z (fun _=>v)) :=
  P043RankOneMap.apply _ _ _

theorem one_smooth (s : OrderedCore x d S hS hAb anchor I C covers 1) :
    ContDiffOn ℝ ∞ (one x d S hS hAb anchor I C covers F s) F.source :=
  P043RankOneMap.smoothOn _ _ _ (localField_smooth x d S hS hAb anchor I C covers s F)

variable (D26 : GG26Data x d S hS hAb anchor)
  (base : ZMod n → Diffeomorph I I M M ∞)

theorem ordered_covariant {q : ℕ} (s : OrderedCore x d S hS hAb anchor I C covers q)
    (hs : OrderedSigned x d S hS hAb anchor D26 I C covers base s)
    (G : PartialDiffeomorph 𝓘(ℝ,NativeE m) I (NativeE m) M ∞)
    (sigma : NativeE m→NativeE m) (k : ZMod n) (z : NativeE m)
    (hzF : z∈F.source) (hzG : sigma z∈G.source) (hσ : ContDiffAt ℝ ∞ sigma z)
    (hgerm : (fun y=>G (sigma y))=ᶠ[𝓝 z](fun y=>base k (F y)))
    (v : Fin q→NativeE m) :
    ordered x d S hS hAb anchor I C covers G s (sigma z) (fun j=>fderiv ℝ sigma z (v j)) =
      P026FullModelPieces.capAction (S:=S) anchor k
        (ordered x d S hS hAb anchor I C covers F s z v) := by
  rw [ordered_apply,ordered_apply]
  have h := localField_signed_germ x d S hS hAb anchor I C covers s F
    D26 base hs G sigma k z hzF hzG hσ hgerm v
  exact (congrArg (frame).symm h).trans (D26.read k _)

theorem one_covariant (s : OrderedCore x d S hS hAb anchor I C covers 1)
    (hs : OrderedSigned x d S hS hAb anchor D26 I C covers base s)
    (G : PartialDiffeomorph 𝓘(ℝ,NativeE m) I (NativeE m) M ∞)
    (sigma : NativeE m→NativeE m) (k : ZMod n) (z : NativeE m)
    (hzF : z∈F.source) (hzG : sigma z∈G.source) (hσ : ContDiffAt ℝ ∞ sigma z)
    (hgerm : (fun y=>G (sigma y))=ᶠ[𝓝 z](fun y=>base k (F y))) (v : NativeE m) :
    one x d S hS hAb anchor I C covers G s (sigma z) (fderiv ℝ sigma z v) =
      P026FullModelPieces.capAction (S:=S) anchor k
        (one x d S hS hAb anchor I C covers F s z v) := by
  rw [one_apply,one_apply]
  have h := localField_signed_germ x d S hS hAb anchor I C covers s F
    D26 base hs G sigma k z hzF hzG hσ hgerm (fun _=>v)
  exact (congrArg (frame).symm h).trans (D26.read k _)

#print axioms ordered_covariant
#print axioms one_covariant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeSourceFields
end
