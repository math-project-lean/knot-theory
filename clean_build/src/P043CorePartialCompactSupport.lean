import P043RotationPartialSigned
import P043RotationNativeSourceLinearity

/-! Compact-support transport for the unchanged native partial copies.
The two matching cutoffs are supported in the two actual open domains.
The compact support is derived from the input core, never supplied as an
extra output-core hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationPartialCopy
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates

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
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M,∃ i,p∈(C i).source)
  (D : κ → PartialDiffeomorph J 𝓘(ℝ,NativeE m) N (NativeE m) ∞)
  (newcovers : ∀ p : N,∃ i,p∈(D i).source)
  (F : PartialDiffeomorph J I N M ∞)
  {q : ℕ}

local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor

theorem tangent_zero_outside (s : OrderedCore x d S hS hAb anchor I C covers q)
    (K : Set M)
    (hzero : ∀ i z,z∈(C i).target → (C i).symm z∉K → s.val i z=0)
    (p : M) (hp : p∉K) : tangent x d S hS hAb anchor I C covers s p=0 := by
  obtain ⟨i,hi⟩ := covers p
  apply ContinuousMultilinearMap.ext
  intro v
  rw [tangent_at_chart x d S hS hAb anchor I C covers s i p hi]
  have hk : (C i).symm (C i p)∉K := by
    erw [(C i).left_inv hi]
    exact hp
  have hz := hzero i (C i p) ((C i).map_source hi) hk
  rw [hz]
  rfl

def pulledSupport (g : M → ℝ) (K : Set M) : Set N := F.symm '' (K∩tsupport g)

theorem pulledSupport_compact (g : M → ℝ) (hg : tsupport g⊆F.target)
    (K : Set M) (hK : IsCompact K) : IsCompact (pulledSupport I J F g K) := by
  apply (hK.inter_right isClosed_closure).image_of_continuousOn
  exact F.symm.toOpenPartialHomeomorph.continuousOn.mono
    (fun _ h => hg h.2)

theorem localField_zero_outside_pulledSupport
    (s : OrderedCore x d S hS hAb anchor I C covers q)
    (f : N → ℝ) (g : M → ℝ) (hf : tsupport f⊆F.source)
    (hmatch : ∀ p∈F.source,f p=g (F p))
    (K : Set M)
    (hzero : ∀ i z,z∈(C i).target → (C i).symm z∉K → s.val i z=0)
    (j : κ) (z : NativeE m) (hp : (D j).symm z∉pulledSupport I J F g K) :
    localField x d S hS hAb anchor I J C covers D F s f j z=0 := by
  let p := (D j).symm z
  by_cases hz : f p=0
  · apply ContinuousMultilinearMap.ext
    intro v
    change f p • _=(0 : V)
    rw [hz]
    exact zero_smul ℝ _
  · have hs : p∈F.source := hf (subset_tsupport _ hz)
    have hgn : g (F p)≠0 := by rwa [←hmatch p hs]
    have hk : F p∉K := by
      intro h
      exact hp ⟨F p,⟨h,subset_tsupport _ hgn⟩,F.left_inv hs⟩
    have ht := tangent_zero_outside x d S hS hAb anchor I C covers s K hzero (F p) hk
    apply ContinuousMultilinearMap.ext
    intro v
    change f p • tangent x d S hS hAb anchor I C covers s (F p)
      (fun a => mfderiv J I F p
        (mfderiv 𝓘(ℝ,NativeE m) J (D j).symm z (v a)))=0
    rw [ht]
    exact smul_zero _

def pairedCore (s : OrderedCore x d S hS hAb anchor I C covers q)
    (f : N → ℝ) (g : M → ℝ)
    (hfs : ContMDiff J 𝓘(ℝ) ∞ f) (hf : tsupport f⊆F.source)
    (hg : tsupport g⊆F.target) (hmatch : ∀ p∈F.source,f p=g (F p)) :
    OrderedCore x d S hS hAb anchor J D newcovers q := by
  let K := (NativeCompactCore.core_compactlySupported s).choose
  have hK := (NativeCompactCore.core_compactlySupported s).choose_spec.1
  have hzero := (NativeCompactCore.core_compactlySupported s).choose_spec.2
  exact core x d S hS hAb anchor I J C covers D newcovers F s f hfs hf
    (pulledSupport I J F g K) (pulledSupport_compact I J F g hg K hK)
    (fun j z _ hp => localField_zero_outside_pulledSupport
      x d S hS hAb anchor I J C covers D F s f g hf hmatch K hzero j z hp)

theorem pairedCore_read (s : OrderedCore x d S hS hAb anchor I C covers q)
    (f : N → ℝ) (g : M → ℝ)
    (hfs : ContMDiff J 𝓘(ℝ) ∞ f) (hf : tsupport f⊆F.source)
    (hg : tsupport g⊆F.target) (hmatch : ∀ p∈F.source,f p=g (F p))
    (j : κ) (z : NativeE m) :
    (pairedCore x d S hS hAb anchor I J C covers D newcovers F s f g hfs hf hg hmatch).val j z=
      family x d S hS hAb anchor I J C covers D F s f j z := rfl

def pairedLinear (f : N → ℝ) (g : M → ℝ)
    (hfs : ContMDiff J 𝓘(ℝ) ∞ f) (hf : tsupport f⊆F.source)
    (hg : tsupport g⊆F.target) (hmatch : ∀ p∈F.source,f p=g (F p)) :
    OrderedCore x d S hS hAb anchor I C covers q →ₗ[ℝ]
      OrderedCore x d S hS hAb anchor J D newcovers q where
  toFun s := pairedCore x d S hS hAb anchor I J C covers D newcovers F s f g hfs hf hg hmatch
  map_add' s t := by
    apply Subtype.ext
    funext j z
    apply ContinuousMultilinearMap.ext
    intro v
    classical
    change family x d S hS hAb anchor I J C covers D F (s+t) f j z v=
      family x d S hS hAb anchor I J C covers D F s f j z v+
      family x d S hS hAb anchor I J C covers D F t f j z v
    by_cases hz : z∈(D j).target
    · simp only [family,if_pos hz]
      change f ((D j).symm z) •
          tangent x d S hS hAb anchor I C covers (s+t) (F ((D j).symm z))
            (fun a=>mfderiv J I F ((D j).symm z)
              (mfderiv 𝓘(ℝ,NativeE m) J (D j).symm z (v a)))=
        f ((D j).symm z) •
          tangent x d S hS hAb anchor I C covers s (F ((D j).symm z))
            (fun a=>mfderiv J I F ((D j).symm z)
              (mfderiv 𝓘(ℝ,NativeE m) J (D j).symm z (v a)))+
        f ((D j).symm z) •
          tangent x d S hS hAb anchor I C covers t (F ((D j).symm z))
            (fun a=>mfderiv J I F ((D j).symm z)
              (mfderiv 𝓘(ℝ,NativeE m) J (D j).symm z (v a)))
      rw [P043RotationNativeSourceLinearity.tangent_add,
        ContinuousMultilinearMap.add_apply,smul_add]
    · simp only [family,if_neg hz,
        ContinuousMultilinearMap.zero_apply,add_zero]
  map_smul' c s := by
    apply Subtype.ext
    funext j z
    apply ContinuousMultilinearMap.ext
    intro v
    classical
    change family x d S hS hAb anchor I J C covers D F (c•s) f j z v=
      c•family x d S hS hAb anchor I J C covers D F s f j z v
    by_cases hz : z∈(D j).target
    · simp only [family,if_pos hz]
      change f ((D j).symm z) •
          tangent x d S hS hAb anchor I C covers (c•s) (F ((D j).symm z))
            (fun a=>mfderiv J I F ((D j).symm z)
              (mfderiv 𝓘(ℝ,NativeE m) J (D j).symm z (v a)))=
        c•(f ((D j).symm z) •
          tangent x d S hS hAb anchor I C covers s (F ((D j).symm z))
            (fun a=>mfderiv J I F ((D j).symm z)
              (mfderiv 𝓘(ℝ,NativeE m) J (D j).symm z (v a))))
      rw [P043RotationNativeSourceLinearity.tangent_smul,ContinuousMultilinearMap.smul_apply]
      exact smul_comm _ _ _
    · simp only [family,if_neg hz,ContinuousMultilinearMap.zero_apply,smul_zero]

#print axioms pairedCore
#print axioms pairedLinear
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationPartialCopy
