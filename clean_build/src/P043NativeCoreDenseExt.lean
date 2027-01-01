import P043NativeLocalTensorCore

/-! Equality of old full-native cores is tested on the same dense regular
readings. This will also establish linearity and the actual rotation
identities without imposing a linear choice of local extensions. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 220000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeLocalTensorCore
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas
open P043RotationNativeCoordinates P043NativeLocalTensorDescent
universe u v w a
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ} [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type a} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m q : ℕ} {ι : Type v}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M,∃ i,p∈(C i).source)
  (O : Set M)
  (dense : ∀ (i : ι) (U : Set (NativeE m)), IsOpen U → U⊆(C i).target →
    U⊆closure (U∩regularSet I C O i))

include dense in
theorem core_ext_on_regular
    (s t : OrderedCore x d S hS hAb anchor I C covers q)
    (he : ∀ i z,z∈regularSet I C O i → s.val i z=t.val i z) : s=t := by
  apply Subtype.ext
  funext i z
  by_cases hz : z∈(C i).target
  · have hread : EqOn (s.val i) (t.val i) ((C i).target∩regularSet I C O i) :=
      fun y hy=>he i y hy.2
    exact hread.of_subset_closure
      (NativeCompactCore.core_smooth s i).continuousOn
      (NativeCompactCore.core_smooth t i).continuousOn
      inter_subset_left (dense i (C i).target (C i).open_target (Subset.refl _)) hz
  · exact (s.property.2.2.2 i z hz).trans (t.property.2.2.2 i z hz).symm

include dense in
theorem core_ext_on_tangent
    (s t : OrderedCore x d S hS hAb anchor I C covers q)
    (he : ∀ p,p∈O → tangent x d S hS hAb anchor I C covers s p=
      tangent x d S hS hAb anchor I C covers t p) : s=t := by
  apply core_ext_on_regular x d S hS hAb anchor I C covers O dense s t
  intro i z hz
  apply ContinuousMultilinearMap.ext
  intro v
  have hs := tangent_chart x d S hS hAb anchor I C covers s i z hz.1 v
  have ht := tangent_chart x d S hS hAb anchor I C covers t i z hz.1 v
  rw [he ((C i).symm z) hz.2] at hs
  exact hs.symm.trans ht

#print axioms core_ext_on_regular
#print axioms core_ext_on_tangent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeLocalTensorCore
