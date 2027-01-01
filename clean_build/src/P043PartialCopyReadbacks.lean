import P043CorePartialCompactSupport

/-! Exact coordinate-free readings of the two actual partial copies.
These formulas retain the genuine differential of the posting and prove
zero outside its source from the actual cutoff support. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043PartialCopyReadbacks
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037MetricGluing
open P043RotationNativeCoordinates P043RotationPartialCopy
universe u v w r w' r'
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M N : Type v} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  {E' : Type w'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type r'} [TopologicalSpace H'] [ChartedSpace H' N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  {m : ℕ} {ι κ : Type v}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (D : κ→PartialDiffeomorph J 𝓘(ℝ,NativeE m) N (NativeE m) ∞)
  (newcovers : ∀p : N,∃i,p∈(D i).source)
  (F : PartialDiffeomorph J I N M ∞)
  {q : ℕ} (s : OrderedCore x d S hS hAb anchor I C covers q)
  (f : N→ℝ) (g : M→ℝ)
  (hfs : ContMDiff J 𝓘(ℝ) ∞ f) (hf : tsupport f⊆F.source)
  (hg : tsupport g⊆F.target) (hmatch : ∀p∈F.source,f p=g (F p))
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor

include hmatch in
theorem match_target (p : M) (hp : p∈F.target) : g p=f (F.symm p) := by
  have h := hmatch (F.symm p) (F.map_target hp)
  exact (h.trans (congrArg g (F.right_inv hp))).symm

include hf in
theorem scalar_zero_outside (p : N) (hp : p∉F.source) : f p=0 := by
  by_contra h
  exact hp (hf (subset_tsupport f h))

include hf in
theorem localField_zero_outside (j : κ) (z : NativeE m)
    (hp : (D j).symm z∉F.source) :
    localField x d S hS hAb anchor I J C covers D F s f j z=0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  change f ((D j).symm z) • _=(0 : V)
  rw [scalar_zero_outside I J F f hf _ hp]
  exact zero_smul ℝ _

include hf in
theorem family_zero_outside (j : κ) (z : NativeE m)
    (hp : (D j).symm z∉F.source) :
    family x d S hS hAb anchor I J C covers D F s f j z=0 := by
  classical
  by_cases hz : z∈(D j).target
  · rw [family_read x d S hS hAb anchor I J C covers D F s f j z hz]
    exact localField_zero_outside x d S hS hAb anchor I J C covers D F s f hf j z hp
  · exact if_neg hz

theorem pairedCore_tangent (p : N) (v : Fin q→E') :
    tangent x d S hS hAb anchor J D newcovers
      (pairedCore x d S hS hAb anchor I J C covers D newcovers F s f g hfs hf hg hmatch) p v=
      f p • tangent x d S hS hAb anchor I C covers s (F p)
        (fun a=>mfderiv J I F p (v a)) := by
  obtain ⟨j,hj⟩ := newcovers p
  rw [tangent_at_chart x d S hS hAb anchor J D newcovers
    (pairedCore x d S hS hAb anchor I J C covers D newcovers F s f g hfs hf hg hmatch) j p hj,
    pairedCore_read,family_read x d S hS hAb anchor I J C covers D F s f j _
      ((D j).map_source hj)]
  change f ((D j).symm (D j p)) • tangent x d S hS hAb anchor I C covers s
    (F ((D j).symm (D j p)))
    (fun a=>mfderiv J I F ((D j).symm (D j p))
      (mfderiv 𝓘(ℝ,NativeE m) J (D j).symm (D j p)
        (mfderiv J 𝓘(ℝ,NativeE m) (D j) p (v a))))=_
  have hp : (D j).symm (D j p)=p := (D j).left_inv hj
  have hv : (fun a=>mfderiv 𝓘(ℝ,NativeE m) J (D j).symm (D j p)
        (mfderiv J 𝓘(ℝ,NativeE m) (D j) p (v a)))=v := by
    funext a
    exact partial_right_tangent 𝓘(ℝ,NativeE m) J (D j).symm p hj (v a)
  exact (congrArg (fun y : N=>f y • tangent x d S hS hAb anchor I C covers s (F y)
    (fun a=>mfderiv J I F y
      (mfderiv 𝓘(ℝ,NativeE m) J (D j).symm (D j p)
        (mfderiv J 𝓘(ℝ,NativeE m) (D j) p (v a))))) hp).trans
    (congrArg (fun w : Fin q→E'=>f p • tangent x d S hS hAb anchor I C covers s (F p)
      (fun a=>mfderiv J I F p (w a))) hv)

theorem pairedCore_tangent_outside (p : N) (hp : p∉F.source) :
    tangent x d S hS hAb anchor J D newcovers
      (pairedCore x d S hS hAb anchor I J C covers D newcovers F s f g hfs hf hg hmatch) p=0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  rw [pairedCore_tangent,scalar_zero_outside I J F f hf p hp]
  exact zero_smul ℝ _

theorem pairedCore_val_outside (j : κ) (z : NativeE m)
    (hp : (D j).symm z∉F.source) :
    (pairedCore x d S hS hAb anchor I J C covers D newcovers F s f g hfs hf hg hmatch).val j z=0 := by
  rw [pairedCore_read]
  exact family_zero_outside x d S hS hAb anchor I J C covers D F s f hf j z hp

#print axioms pairedCore_tangent
#print axioms pairedCore_tangent_outside
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043PartialCopyReadbacks
