import P043RotationNativeLocalField

/-! Genuine alternation is preserved by the actual manifold tangent tensor
and its full-slot local pullback. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 180000
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeAlternation
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates P043RotationNativeLocalField
universe u v w a
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type a} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  {q : ℕ} (s : OrderedCore x d S hS hAb anchor I C covers q)

/-- The native field is a genuine alternating tensor on its full charts. -/
def IsAlternating : Prop :=
  ∀ i z, z∈(C i).target → ∀ (v : Fin q→NativeE m) (j k : Fin q),
    v j=v k → j≠k → s.val i z v=0

variable (hAlt : IsAlternating x d S hS hAb anchor I C covers s)
include hAlt in
theorem tangent_zero (p : M) (v : Fin q→E) (j k : Fin q)
    (hv : v j=v k) (hjk : j≠k) : tangent x d S hS hAb anchor I C covers s p v=0 := by
  obtain ⟨i,hi⟩ := covers p
  rw [tangent_at_chart x d S hS hAb anchor I C covers s i p hi]
  exact hAlt i (C i p) ((C i).map_source hi) _ j k (congrArg _ hv) hjk

include hAlt in
theorem localField_zero
    (F : PartialDiffeomorph 𝓘(ℝ,NativeE m) I (NativeE m) M ∞)
    (z : NativeE m) (v : Fin q→NativeE m) (j k : Fin q)
    (hv : v j=v k) (hjk : j≠k) :
    localField x d S hS hAb anchor I C covers s F z v=0 := by
  exact tangent_zero x d S hS hAb anchor I C covers s hAlt (F z) _ j k
    (congrArg _ hv) hjk

#print axioms localField_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeAlternation
end
