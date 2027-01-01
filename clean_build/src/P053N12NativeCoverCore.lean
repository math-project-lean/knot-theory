import P053E29OriginalNativeCoordinates
/-! Assembly of the unchanged manifold-cover native core from its actual
all-slot covariance. The coordinate derivative, coefficient fibre, and
compact physical support are exactly those of the preserved P037 cover. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeCoordinates
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas

universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  {q : ℕ}

local notation "A" => ofDiffeomorphicCover I C covers
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "R" => nativeOrdered x d S hS hAb anchor A q

theorem compatible_of_covariance (f : ι→NativeE m→NativeOrdered m q V)
    (h : ∀i j z,z∈(overlap I C i j).source→∀v : Fin q→NativeE m,
      f j (overlap I C i j z) (fun a=>fderiv ℝ (overlap I C i j) z (v a))=f i z v) :
    NativeCompactCore.Compatible A (fun _=>NativeOrdered m q V)
      (R).toNativeLinearTransport f := by
  constructor
  · intro i k z hz
    apply ContinuousMultilinearMap.ext
    intro v
    erw [(R).deck_apply i k z hz]
  · intro a z hz
    apply ContinuousMultilinearMap.ext
    intro v
    erw [(R).overlap_apply a z hz]
    have hc := h a.1 a.2 z hz
      (fun j=>(overlapDerivative I C a.1 a.2 z).symm (v j))
    have hd := overlapDerivative_eq I C a.1 a.2 z hz
    rw [fderivWithin_of_isOpen (overlap I C a.1 a.2).open_source hz] at hd
    rw [←hd] at hc
    change f a.2 (overlap I C a.1 a.2 z) v=
      f a.1 z (fun j=>(overlapDerivative I C a.1 a.2 z).symm (v j))
    simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using hc

def ofCovariant (f : ι→NativeE m→NativeOrdered m q V)
    (hs : ∀i,ContDiffOn ℝ ∞ (f i) (C i).target)
    (hc : ∀i j z,z∈(overlap I C i j).source→∀v : Fin q→NativeE m,
      f j (overlap I C i j z) (fun a=>fderiv ℝ (overlap I C i j) z (v a))=f i z v)
    (K : Set M) (hK : IsCompact K)
    (hzero : ∀i z,z∈(C i).target→(C i).symm z∉K→f i z=0)
    (hoff : ∀i z,z∉(C i).target→f i z=0) :
    OrderedCore x d S hS hAb anchor I C covers q :=
  NativeCompactCore.ofFamily f hs
    (compatible_of_covariance x d S hS hAb anchor I C covers f hc)
    K hK hzero hoff

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeCoordinates
