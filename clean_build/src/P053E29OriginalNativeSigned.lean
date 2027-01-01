import P053E29OriginalNativeCoordinates

/-! The existing global finite-action condition, read in actual tangent
slots and then in a genuine global coordinate. This is the signed-core
bridge needed by the physical quotient atlas. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeCoordinates
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037MetricGluing

universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M, ∃ i, p ∈ (C i).source)
  (base : ZMod n → Diffeomorph I I M M ∞)

local notation "V" => InitialFibre x d S hS hAb anchor

def OrderedSigned {q : ℕ} (s : OrderedCore x d S hS hAb anchor I C covers q) : Prop :=
  ∀ k i j z, z ∈ (globalDeckChange I C base k i j).source →
    ∀ v : Fin q→NativeE m,
      s.val j (globalDeckChange I C base k i j z)
        (fun a=>fderiv ℝ (globalDeckChange I C base k i j) z (v a)) =
      signedTransport x d S hS hAb anchor D26 k (s.val i z v)

variable {q : ℕ} (s : OrderedCore x d S hS hAb anchor I C covers q)
  (hs : OrderedSigned x d S hS hAb anchor D26 I C covers base s)

include hs in
theorem tangent_signed (k : ZMod n) (p : M) (v : Fin q → E) :
    tangent x d S hS hAb anchor I C covers s (base k p)
      (fun a=>mfderiv I I (base k) p (v a)) =
    signedTransport x d S hS hAb anchor D26 k
      (tangent x d S hS hAb anchor I C covers s p v) := by
  obtain ⟨i,hi⟩ := covers p
  obtain ⟨j,hj⟩ := covers (base k p)
  let G := globalDeckChange I C base k i j
  have hz : C i p ∈ G.source := by
    refine ⟨⟨(C i).map_source hi,mem_univ _⟩,?_⟩
    change base k ((C i).symm (C i p)) ∈ (C j).source
    erw [(C i).left_inv hi]
    exact hj
  have heq : (G ∘ C i) =ᶠ[𝓝 p] (C j ∘ base k) := by
    filter_upwards [(C i).open_source.mem_nhds hi] with y hy
    change C j (base k ((C i).symm (C i y)))=C j (base k y)
    erw [(C i).left_inv hy]
  have hd := heq.mfderiv_eq (I:=I) (I':=𝓘(ℝ,NativeE m))
  rw [mfderiv_comp p (G.mdifferentiableAt (by simp) hz)
    ((C i).mdifferentiableAt (by simp) hi),
    mfderiv_comp p ((C j).mdifferentiableAt (by simp) hj)
      ((base k).contMDiff.mdifferentiable (by simp) p),mfderiv_eq_fderiv] at hd
  have hv : (fun a=>fderiv ℝ G (C i p) (mfderiv I 𝓘(ℝ,NativeE m) (C i) p (v a))) =
      (fun a=>mfderiv I 𝓘(ℝ,NativeE m) (C j) (base k p)
        (mfderiv I I (base k) p (v a))) := by
    funext a
    exact congrArg (fun T=>T (v a)) hd
  have h := hs k i j (C i p) hz (fun a=>mfderiv I 𝓘(ℝ,NativeE m) (C i) p (v a))
  change s.val j (G (C i p))
    (fun a=>fderiv ℝ G (C i p) (mfderiv I 𝓘(ℝ,NativeE m) (C i) p (v a))) = _ at h
  rw [hv] at h
  have hg : G (C i p)=C j (base k p) := by
    change C j (base k ((C i).symm (C i p)))=_
    erw [(C i).left_inv hi]
  rw [hg] at h
  rw [tangent_at_chart x d S hS hAb anchor I C covers s j (base k p) hj,
    tangent_at_chart x d S hS hAb anchor I C covers s i p hi]
  exact h

variable (L : Diffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (G : ZMod n → NativeE m ≃L[ℝ] NativeE m)
  (hconj : ∀ k z, L.symm (G k z)=base k (L.symm z))

include hs hconj in
theorem globalField_signed (k : ZMod n) (z : NativeE m) (v : Fin q → NativeE m) :
    globalField x d S hS hAb anchor I C covers s L (G k z) (fun a=>G k (v a)) =
      signedTransport x d S hS hAb anchor D26 k
        (globalField x d S hS hAb anchor I C covers s L z v) := by
  have heq : (L.symm ∘ G k)=(base k ∘ L.symm) := funext (hconj k)
  have heq' : (L.symm ∘ G k) =ᶠ[𝓝 z] (base k ∘ L.symm) :=
    Filter.Eventually.of_forall (fun y => congrFun heq y)
  have hd := heq'.mfderiv_eq (I:=𝓘(ℝ,NativeE m)) (I':=I)
  rw [mfderiv_comp z (L.symm.contMDiff.mdifferentiable (by simp) (G k z))
      (G k).mdifferentiableAt,
    mfderiv_comp z ((base k).contMDiff.mdifferentiable (by simp) (L.symm z))
      (L.symm.contMDiff.mdifferentiable (by simp) z),
    ContinuousLinearEquiv.mfderiv_eq] at hd
  change (mfderiv 𝓘(ℝ,NativeE m) I L.symm (G k z)).comp (G k).toContinuousLinearMap =
    (mfderiv I I (base k) (L.symm z)).comp
      (mfderiv 𝓘(ℝ,NativeE m) I L.symm z) at hd
  have hv : (fun a=>mfderiv 𝓘(ℝ,NativeE m) I L.symm (G k z) (G k (v a))) =
      (fun a=>mfderiv I I (base k) (L.symm z)
        (mfderiv 𝓘(ℝ,NativeE m) I L.symm z (v a))) := by
    funext a
    exact congrArg (fun T=>T (v a)) hd
  change tangent x d S hS hAb anchor I C covers s (L.symm (G k z))
      (fun a=>mfderiv 𝓘(ℝ,NativeE m) I L.symm (G k z) (G k (v a))) = _
  erw [hv,hconj]
  exact tangent_signed x d S hS hAb anchor D26 I C covers base s hs k (L.symm z)
    (fun a=>mfderiv 𝓘(ℝ,NativeE m) I L.symm z (v a))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeCoordinates
