import P043RotationNativeLocalField

/-! Recover the actual native tangent from local/global parameter readings. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeCoordinates
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037MetricGluing P043RotationNativeLocalField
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
  {q : ℕ} (s : OrderedCore x d S hS hAb anchor I C covers q)

theorem tangent_of_localField
    (F : PartialDiffeomorph 𝓘(ℝ,NativeE m) I (NativeE m) M ∞)
    (p : M) (hp : p∈F.target) (v : Fin q→E) :
    tangent x d S hS hAb anchor I C covers s p v=
      localField x d S hS hAb anchor I C covers s F (F.symm p)
        (fun k=>mfderiv I 𝓘(ℝ,NativeE m) F.symm p (v k)) := by
  change _=tangent x d S hS hAb anchor I C covers s (F (F.symm p))
    (fun k=>mfderiv 𝓘(ℝ,NativeE m) I F (F.symm p)
      (mfderiv I 𝓘(ℝ,NativeE m) F.symm p (v k)))
  have hv : (fun k=>mfderiv 𝓘(ℝ,NativeE m) I F (F.symm p)
      (mfderiv I 𝓘(ℝ,NativeE m) F.symm p (v k)))=v := by
    funext k
    exact partial_right_tangent 𝓘(ℝ,NativeE m) I F p hp (v k)
  exact (congrArg (fun y : M=>tangent x d S hS hAb anchor I C covers s y v)
    (F.right_inv hp)).symm.trans
      (congrArg (fun a : Fin q→E=>tangent x d S hS hAb anchor I C covers s (F (F.symm p)) a) hv.symm)

theorem tangent_of_globalField
    (L : Diffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
    (p : M) (v : Fin q→E) :
    tangent x d S hS hAb anchor I C covers s p v=
      globalField x d S hS hAb anchor I C covers s L (L p)
        (fun k=>mfderiv I 𝓘(ℝ,NativeE m) L p (v k)) := by
  exact tangent_of_localField x d S hS hAb anchor I C covers s
    L.symm.toPartialDiffeomorph p (mem_univ _) v

#print axioms tangent_of_localField
#print axioms tangent_of_globalField
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeCoordinates
