import P043RotationNativeSourceFields

/-! The true manifold tangent reading and full-slot source pullbacks are
linear in the varying native core. All chart and frame choices are fixed
by the geometry, independently of that core. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeSourceLinearity
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates P043RotationNativeLocalField
open P043RotationNativeSourceFields
universe u v w a
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type a} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀p:M,∃i,p∈(C i).source)
local notation "V" => InitialFibre x d S hS hAb anchor

local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor

theorem tangent_add {r : ℕ} (s t : OrderedCore x d S hS hAb anchor I C covers r) (p : M) :
    tangent x d S hS hAb anchor I C covers (s+t) p=
      tangent x d S hS hAb anchor I C covers s p+tangent x d S hS hAb anchor I C covers t p := by
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

theorem tangent_smul {r : ℕ} (c : ℝ) (s : OrderedCore x d S hS hAb anchor I C covers r) (p : M) :
    tangent x d S hS hAb anchor I C covers (c•s) p=
      c•tangent x d S hS hAb anchor I C covers s p := by
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

variable (F : PartialDiffeomorph 𝓘(ℝ,NativeE m) I (NativeE m) M ∞)

theorem localField_add {r : ℕ} (s t : OrderedCore x d S hS hAb anchor I C covers r) (z : NativeE m) :
    localField x d S hS hAb anchor I C covers (s+t) F z=
      localField x d S hS hAb anchor I C covers s F z+localField x d S hS hAb anchor I C covers t F z := by
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

theorem localField_smul {r : ℕ} (c : ℝ) (s : OrderedCore x d S hS hAb anchor I C covers r) (z : NativeE m) :
    localField x d S hS hAb anchor I C covers (c•s) F z=
      c•localField x d S hS hAb anchor I C covers s F z := by
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

theorem ordered_add {r : ℕ} (s t : OrderedCore x d S hS hAb anchor I C covers r) (z : NativeE m) :
    ordered x d S hS hAb anchor I C covers F (s+t) z=
      ordered x d S hS hAb anchor I C covers F s z+ordered x d S hS hAb anchor I C covers F t z := by
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [ContinuousMultilinearMap.add_apply]
  rw [ordered_apply,ordered_apply,ordered_apply,localField_add,ContinuousMultilinearMap.add_apply,map_add]

theorem ordered_smul {r : ℕ} (c : ℝ) (s : OrderedCore x d S hS hAb anchor I C covers r) (z : NativeE m) :
    ordered x d S hS hAb anchor I C covers F (c•s) z=
      c•ordered x d S hS hAb anchor I C covers F s z := by
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [ContinuousMultilinearMap.smul_apply]
  rw [ordered_apply,ordered_apply,localField_smul,ContinuousMultilinearMap.smul_apply,map_smul]

theorem one_add (s t : OrderedCore x d S hS hAb anchor I C covers 1) (z : NativeE m) :
    one x d S hS hAb anchor I C covers F (s+t) z=
      one x d S hS hAb anchor I C covers F s z+one x d S hS hAb anchor I C covers F t z := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.add_apply]
  rw [one_apply,one_apply,one_apply,localField_add,ContinuousMultilinearMap.add_apply,map_add]

theorem one_smul (c : ℝ) (s : OrderedCore x d S hS hAb anchor I C covers 1) (z : NativeE m) :
    one x d S hS hAb anchor I C covers F (c•s) z=
      c•one x d S hS hAb anchor I C covers F s z := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.smul_apply]
  rw [one_apply,one_apply,localField_smul,ContinuousMultilinearMap.smul_apply,map_smul]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeSourceLinearity
