import P043PartialCopyReadbacks

/-! The actual two partial-copy columns compose to the square of their
matching cutoff. The genuine inverse derivative is used only inside the
original posting, as guaranteed by the proved closed-support conditions. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationPartialCopy
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates
open P043PartialCopyReadbacks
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
  {q : ℕ}
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor

theorem core_eq_of_tangent_eq (s t : OrderedCore x d S hS hAb anchor I C covers q)
    (h : ∀p v,tangent x d S hS hAb anchor I C covers s p v=
      tangent x d S hS hAb anchor I C covers t p v) : s=t := by
  apply NativeCompactCore.ext_on
  intro i z hz
  apply ContinuousMultilinearMap.ext
  intro v
  rw [←tangent_chart x d S hS hAb anchor I C covers s i z hz v,
    ←tangent_chart x d S hS hAb anchor I C covers t i z hz v]
  exact h _ _

variable (f : N→ℝ) (g : M→ℝ)
  (hfs : ContMDiff J 𝓘(ℝ) ∞ f) (hgs : ContMDiff I 𝓘(ℝ) ∞ g)
  (hf : tsupport f⊆F.source) (hg : tsupport g⊆F.target)
  (hmatch : ∀p∈F.source,f p=g (F p))
  (hmatchInv : ∀p∈F.target,g p=f (F.symm p))

theorem pairedCore_roundtrip_target
    (s : OrderedCore x d S hS hAb anchor I C covers q) (p : M) (v : Fin q→E) :
    tangent x d S hS hAb anchor I C covers
      (pairedCore x d S hS hAb anchor J I D newcovers C covers F.symm
        (pairedCore x d S hS hAb anchor I J C covers D newcovers F s f g hfs hf hg hmatch)
        g f hgs hg hf hmatchInv) p v=
      g p^2 • tangent x d S hS hAb anchor I C covers s p v := by
  rw [pairedCore_tangent x d S hS hAb anchor J I D newcovers C covers F.symm _
    g f hgs hg hf hmatchInv p v]
  by_cases hz : g p=0
  · rw [hz,zero_smul,zero_pow (by decide : 2≠0),zero_smul]
  · have hp : p∈F.target := hg (subset_tsupport g hz)
    rw [pairedCore_tangent x d S hS hAb anchor I J C covers D newcovers F s
      f g hfs hf hg hmatch (F.symm p) (fun k=>mfderiv I J F.symm p (v k))]
    have hd : (fun k=>mfderiv J I F (F.symm p) (mfderiv I J F.symm p (v k)))=v := by
      funext k
      exact P037MetricGluing.partial_right_tangent J I F p hp (v k)
    have ht := (congrArg (fun y : M=>tangent x d S hS hAb anchor I C covers s y
      (fun k=>mfderiv J I F (F.symm p) (mfderiv I J F.symm p (v k))))
        (F.right_inv hp)).trans
      (congrArg (fun slots : Fin q→E=>tangent x d S hS hAb anchor I C covers s p slots) hd)
    exact (congrArg₂ (fun (c : ℝ) (a : V)=>g p • (c • a))
      (hmatchInv p hp).symm ht).trans (by rw [←mul_smul,pow_two])

theorem pairedCore_roundtrip_source
    (s : OrderedCore x d S hS hAb anchor J D newcovers q) (p : N) (v : Fin q→E') :
    tangent x d S hS hAb anchor J D newcovers
      (pairedCore x d S hS hAb anchor I J C covers D newcovers F
        (pairedCore x d S hS hAb anchor J I D newcovers C covers F.symm s g f hgs hg hf hmatchInv)
        f g hfs hf hg hmatch) p v=
      f p^2 • tangent x d S hS hAb anchor J D newcovers s p v :=
  pairedCore_roundtrip_target x d S hS hAb anchor J I D newcovers C covers F.symm
    g f hgs hfs hg hf hmatchInv hmatch s p v

#print axioms pairedCore_roundtrip_target
#print axioms pairedCore_roundtrip_source
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationPartialCopy
