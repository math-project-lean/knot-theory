import P043RotationAugmentedMetric
import P043RotationNativeInverse

/-! Full native compact cores on the common refinement. Both old and new
chart readbacks are literal, not new compatibility premises. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationAugmentedCore
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates P043RotationAugmentedMetric

universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι→ PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M,∃ i,p∈(C i).source)
  (L : Diffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  {q : ℕ} (s : OrderedCore x d S hS hAb anchor I C covers q)

local notation "AC" => OrderedCore x d S hS hAb anchor I (charts I C L) (cover I C L) q

def ofSupport (K : Set (NativeE m)) (hK : IsCompact K)
    (hs : ∀ z,z∉K→ globalField x d S hS hAb anchor I C covers s L z=0) : AC :=
  pullCore x d S hS hAb anchor I (charts I C L) (cover I C L) L
    (globalField x d S hS hAb anchor I C covers s L)
    (globalField_smooth x d S hS hAb anchor I C covers s L) K hK hs

theorem ofSupport_old (K : Set (NativeE m)) (hK : IsCompact K)
    (hs : ∀ z,z∉K→ globalField x d S hS hAb anchor I C covers s L z=0)
    (i : ι) (z : NativeE m) :
    (ofSupport x d S hS hAb anchor I C covers L s K hK hs).val (.inl i) z=s.val i z := by
  have h := pullCore_globalField x d S hS hAb anchor I C covers L s K hK hs
  exact congrArg (fun t=>t.val i z) h

theorem new_localToGlobal :
    (localToGlobal I (charts I C L) L (.inr ()) : NativeE m→ NativeE m)=id := by
  funext z
  exact L.apply_symm_apply z

theorem ofSupport_new (K : Set (NativeE m)) (hK : IsCompact K)
    (hs : ∀ z,z∉K→ globalField x d S hS hAb anchor I C covers s L z=0)
    (z : NativeE m) :
    (ofSupport x d S hS hAb anchor I C covers L s K hK hs).val (.inr ()) z=
      globalField x d S hS hAb anchor I C covers s L z := by
  apply ContinuousMultilinearMap.ext
  intro v
  change pullFamily x d S hS hAb anchor I (charts I C L) L
      (globalField x d S hS hAb anchor I C covers s L) (.inr ()) z v = _
  rw [pullFamily_read x d S hS hAb anchor I (charts I C L) L _ (.inr ()) z (mem_univ z),
    new_localToGlobal I C L,fderiv_id]
  rfl

def core : AC :=
  ofSupport x d S hS hAb anchor I C covers L s
    (globalField_support x d S hS hAb anchor I C covers s L).choose
    (globalField_support x d S hS hAb anchor I C covers s L).choose_spec.1
    (globalField_support x d S hS hAb anchor I C covers s L).choose_spec.2

theorem core_old (i : ι) (z : NativeE m) :
    (core x d S hS hAb anchor I C covers L s).val (.inl i) z=s.val i z :=
  ofSupport_old x d S hS hAb anchor I C covers L s _ _ _ i z

theorem core_new (z : NativeE m) :
    (core x d S hS hAb anchor I C covers L s).val (.inr ()) z=
      globalField x d S hS hAb anchor I C covers s L z :=
  ofSupport_new x d S hS hAb anchor I C covers L s _ _ _ z

theorem globalField_add (t : OrderedCore x d S hS hAb anchor I C covers q) (z : NativeE m) :
    globalField x d S hS hAb anchor I C covers (s+t) L z=
      globalField x d S hS hAb anchor I C covers s L z+
        globalField x d S hS hAb anchor I C covers t L z := by
  ext v
  rfl

theorem globalField_smul (c : ℝ) (z : NativeE m) :
    globalField x d S hS hAb anchor I C covers (c • s) L z=
      c • globalField x d S hS hAb anchor I C covers s L z := by
  ext v
  rfl


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationAugmentedCore
