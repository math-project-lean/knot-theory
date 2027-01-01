import FrameTransfer
import NativePairNorm
import K036SourceInverse
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm
/-! Off-support tests for the original cutoff pullback. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option maxRecDepth 8840
set_option linter.unusedSectionVars false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace Knot036.Atlas
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates P043RotationPartialCopy
universe u v w r w' r'
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  {M N : Type v} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  {E' : Type w'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type r'} [TopologicalSpace H'] [ChartedSpace H' N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  {m : ℕ} {ι κ : Type v}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (D : κ → PartialDiffeomorph J 𝓘(ℝ,NativeE m) N (NativeE m) ∞)
  (F : PartialDiffeomorph J I N M ∞)
  {q : ℕ} (s : OrderedCore x d S hS hAb anchor I C covers q)
  (f : N → ℝ)

theorem copy_off (j : κ) (z : NativeE m) (hz : z ∈ (D j).target) (h : f ((D j).symm z) = 0) :
    family x d S hS hAb anchor I J C covers D F s f j z = 0 := by
  rw [family_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz]
  unfold localField
  rw [h]
  apply ContinuousMultilinearMap.ext
  intro v
  exact zero_smul ℝ _

theorem copy_null (g : M → ℝ) (hf : tsupport f ⊆ F.source)
    (hm : ∀ p ∈ F.source, f p = g (F p))
    (hs : ∀ i z, z ∈ (C i).target → g ((C i).symm z) ≠ 0 → s.val i z = 0)
    (j : κ) (z : NativeE m) (hz : z ∈ (D j).target) :
    family x d S hS hAb anchor I J C covers D F s f j z = 0 := by
  let p := (D j).symm z
  by_cases h : f p = 0
  · exact copy_off x d S hS hAb anchor I J C covers D F s f j z hz h
  have hp : p ∈ F.source := hf (subset_tsupport f h)
  have ht : g (F p) ≠ 0 := (hm p hp) ▸ h
  obtain ⟨i,hi⟩ := covers (F p)
  have he : g ((C i).symm ((C i) (F p))) ≠ 0 := by
    exact ne_of_eq_of_ne (congrArg g ((C i).left_inv hi)) ht
  have hv := hs i _ ((C i).map_source hi) he
  rw [family_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz]
  apply ContinuousMultilinearMap.ext
  intro v
  change f p • (tangent x d S hS hAb anchor I C covers s (F p)
    (fun k => mfderiv J I F p (mfderiv 𝓘(ℝ,NativeE m) J (D j).symm z (v k)))) = 0
  rw [tangent_at_chart x d S hS hAb anchor I C covers s i (F p) hi, hv]
  exact smul_zero _

#print axioms copy_off
#print axioms copy_null
end Knot036.Atlas
end
