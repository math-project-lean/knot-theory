import P043CorePartialCompactSupport
import P043RotationRankOneCore
import P043RotationNativeAlternation

/-! Signed transport for the paired compact-support construction. The
rank-one map returns the unchanged original signed alternating core. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderSignedTransport
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P039FlatSignedSource P043RotationNativeCoordinates
open P043RotationPartialCopy

universe u v w r w' r'
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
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
  (base : ZMod n→Diffeomorph I I M M ∞)
  (newbase : ZMod n→Diffeomorph J J N N ∞)
  (hsource : ∀k,MapsTo (newbase k) F.source F.source)
  (hF : ∀k p,p∈F.source→F (newbase k p)=base k (F p))

include hsource hF in
theorem symm_source_deck (k : ZMod n) : MapsTo (base k) F.symm.source F.symm.source := by
  intro p hp
  have hq := F.map_target hp
  have hh := (hF k (F.symm p) hq).trans (congrArg (base k) (F.right_inv hp))
  exact hh ▸ F.map_source (hsource k hq)

include hsource hF in
theorem symm_equivariant (k : ZMod n) (p : M) (hp : p∈F.symm.source) :
    F.symm (base k p)=newbase k (F.symm p) := by
  have hq := F.map_target hp
  have hh := (hF k (F.symm p) hq).trans (congrArg (base k) (F.right_inv hp))
  exact (congrArg F.symm hh).symm.trans (F.left_inv (hsource k hq))

variable (f : N→ℝ) (g : M→ℝ)
  (hfs : ContMDiff J 𝓘(ℝ) ∞ f) (hf : tsupport f⊆F.source)
  (hg : tsupport g⊆F.target) (hmatch : ∀p∈F.source,f p=g (F p))
  (hscalar : ∀k p,f (newbase k p)=f p)

include hsource hF hscalar in
theorem pairedCore_signed {q : ℕ}
    (s : OrderedCore x d S hS hAb anchor I C covers q)
    (hs : OrderedSigned x d S hS hAb anchor D26 I C covers base s) :
    OrderedSigned x d S hS hAb anchor D26 J D newcovers newbase
      (pairedCore x d S hS hAb anchor I J C covers D newcovers F s f g hfs hf hg hmatch) :=
  family_signed x d S hS hAb anchor D26 I J C covers D F base newbase
    hsource hF s hs f hf hscalar

theorem pairedCore_alternating {q : ℕ}
    (s : OrderedCore x d S hS hAb anchor I C covers q)
    (hs : P043RotationNativeAlternation.IsAlternating x d S hS hAb anchor I C covers s) :
    P043RotationNativeAlternation.IsAlternating x d S hS hAb anchor J D newcovers
      (pairedCore x d S hS hAb anchor I J C covers D newcovers F s f g hfs hf hg hmatch) := by
  intro j z hz v a b hv hab
  change family x d S hS hAb anchor I J C covers D F s f j z v=0
  rw [family_read x d S hS hAb anchor I J C covers D F s f j z hz]
  change f ((D j).symm z) • tangent x d S hS hAb anchor I C covers s (F ((D j).symm z))
    (fun c=>mfderiv J I F ((D j).symm z)
      (mfderiv 𝓘(ℝ,NativeE m) J (D j).symm z (v c)))=0
  rw [P043RotationNativeAlternation.tangent_zero x d S hS hAb anchor I C covers s hs
    (F ((D j).symm z)) _ a b
    (congrArg (fun w=>mfderiv J I F ((D j).symm z)
      (mfderiv 𝓘(ℝ,NativeE m) J (D j).symm z w)) hv) hab,smul_zero]

theorem signedInclusion_injective :
    Injective (signedInclusion x d S hS hAb anchor D26 I C covers base) := by
  intro s t h
  apply Subtype.ext
  apply NativeCompactCore.ext
  intro i z
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg (fun a => a.val i z v) h

include hsource hF hscalar in
def pairedSigned (s : SignedCore x d S hS hAb anchor D26 I C covers base) :
    SignedCore x d S hS hAb anchor D26 J D newcovers newbase :=
  P043RotationRankOneCore.signed x d S hS hAb anchor D26 J D newcovers newbase
    (pairedLinear x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch
      (signedInclusion x d S hS hAb anchor D26 I C covers base s))
    (pairedCore_signed x d S hS hAb anchor D26 I J C covers D newcovers F base newbase
      hsource hF f g hfs hf hg hmatch hscalar _
      (signedInclusion_signed x d S hS hAb anchor D26 I C covers base s))

include hsource hF hscalar in
theorem pairedSigned_read (s : SignedCore x d S hS hAb anchor D26 I C covers base) :
    signedInclusion x d S hS hAb anchor D26 J D newcovers newbase
      (pairedSigned x d S hS hAb anchor D26 I J C covers D newcovers F base newbase
        hsource hF f g hfs hf hg hmatch hscalar s)=
    pairedLinear x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch
      (signedInclusion x d S hS hAb anchor D26 I C covers base s) :=
  P043RotationRankOneCore.signed_read x d S hS hAb anchor D26 J D newcovers newbase _ _

include hsource hF hscalar in
def pairedSignedLinear : SignedCore x d S hS hAb anchor D26 I C covers base →ₗ[ℝ]
    SignedCore x d S hS hAb anchor D26 J D newcovers newbase where
  toFun := pairedSigned x d S hS hAb anchor D26 I J C covers D newcovers F base newbase
    hsource hF f g hfs hf hg hmatch hscalar
  map_add' s t := by
    apply signedInclusion_injective x d S hS hAb anchor D26 J D newcovers newbase
    simp only [pairedSigned_read,map_add]
  map_smul' c s := by
    apply signedInclusion_injective x d S hS hAb anchor D26 J D newcovers newbase
    simp only [pairedSigned_read,map_smul,RingHom.id_apply]

#print axioms pairedCore_signed
#print axioms pairedSignedLinear
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderSignedTransport
