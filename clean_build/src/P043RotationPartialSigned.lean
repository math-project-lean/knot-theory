import P043RotationPartialCopy
import P043RotationNativeSigned

/-! The actual finite signed law for cutoff pullback through an equivariant
open posting. Both its value and every tangent slot use the original map. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationPartialCopy
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P039FlatSignedSource P043RotationNativeCoordinates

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
  (C : ι→ PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (D : κ→ PartialDiffeomorph J 𝓘(ℝ,NativeE m) N (NativeE m) ∞)
  (newcovers : ∀p : N,∃i,p∈(D i).source)
  (F : PartialDiffeomorph J I N M ∞)
  (base : ZMod n→ Diffeomorph I I M M ∞)
  (newbase : ZMod n→ Diffeomorph J J N N ∞)
  (hsource : ∀k,MapsTo (newbase k) F.source F.source)
  (hF : ∀k p,p∈F.source→ F (newbase k p)=base k (F p))
  {q : ℕ} (s : OrderedCore x d S hS hAb anchor I C covers q)
  (hs : OrderedSigned x d S hS hAb anchor D26 I C covers base s)

local notation "V" => InitialFibre x d S hS hAb anchor

include hsource hF hs in
theorem pointTensor_signed (k : ZMod n) (p : N) (hp : p∈F.source)
    (v : Fin q→ E') :
    pointTensor x d S hS hAb anchor I J C covers F s (newbase k p)
      (fun a=> mfderiv J J (newbase k) p (v a))=
    signedTransport x d S hS hAb anchor D26 k
      (pointTensor x d S hS hAb anchor I J C covers F s p v) := by
  have he : (F ∘ newbase k)=ᶠ[𝓝 p] (base k ∘ F) := by
    filter_upwards [F.open_source.mem_nhds hp] with y hy
    exact hF k y hy
  have hd := he.mfderiv_eq (I:=J) (I':=I)
  rw [mfderiv_comp p (F.mdifferentiableAt (by simp) (hsource k hp))
      ((newbase k).contMDiff.mdifferentiable (by simp) p),
    mfderiv_comp p ((base k).contMDiff.mdifferentiable (by simp) (F p))
      (F.mdifferentiableAt (by simp) hp)] at hd
  have hv : (fun a=> mfderiv J I F (newbase k p)
      (mfderiv J J (newbase k) p (v a)))=
      (fun a=> mfderiv I I (base k) (F p) (mfderiv J I F p (v a))) := by
    funext a
    exact congrArg (fun L=> L (v a)) hd
  change tangent x d S hS hAb anchor I C covers s (F (newbase k p))
      (fun a=> mfderiv J I F (newbase k p) (mfderiv J J (newbase k) p (v a)))=_
  rw [hv,hF k p hp]
  exact tangent_signed x d S hS hAb anchor D26 I C covers base s hs k (F p)
    (fun a=> mfderiv J I F p (v a))

theorem inverse_deck (k : ZMod n) (i j : κ) (z : NativeE m)
    (hz : z∈(globalDeckChange J D newbase k i j).source) :
    (D j).symm (globalDeckChange J D newbase k i j z)=newbase k ((D i).symm z) :=
  (D j).left_inv hz.2

theorem inverse_deck_derivative (k : ZMod n) (i j : κ) (z : NativeE m)
    (hz : z∈(globalDeckChange J D newbase k i j).source) :
    (mfderiv 𝓘(ℝ,NativeE m) J (D j).symm (globalDeckChange J D newbase k i j z)).comp
      (fderiv ℝ (globalDeckChange J D newbase k i j) z)=
    (mfderiv J J (newbase k) ((D i).symm z)).comp
      (mfderiv 𝓘(ℝ,NativeE m) J (D i).symm z) := by
  let G := globalDeckChange J D newbase k i j
  have he : ((D j).symm ∘ G)=ᶠ[𝓝 z] (newbase k ∘ (D i).symm) := by
    filter_upwards [G.open_source.mem_nhds hz] with y hy
    exact inverse_deck J D newbase k i j y hy
  have hd := he.mfderiv_eq (I:=𝓘(ℝ,NativeE m)) (I':=J)
  rw [mfderiv_comp z ((D j).symm.mdifferentiableAt (by simp) ((D j).map_source hz.2))
      (G.mdifferentiableAt (by simp) hz),
    mfderiv_comp z ((newbase k).contMDiff.mdifferentiable (by simp) ((D i).symm z))
      ((D i).symm.mdifferentiableAt (by simp) hz.1.1),mfderiv_eq_fderiv] at hd
  exact hd

variable (f : N→ ℝ) (hsupport : tsupport f⊆F.source)
  (hscalar : ∀k p,f (newbase k p)=f p)

include hsource hF hs hsupport hscalar in
theorem localField_signed (k : ZMod n) (i j : κ) (z : NativeE m)
    (hz : z∈(globalDeckChange J D newbase k i j).source) (v : Fin q→ NativeE m) :
    localField x d S hS hAb anchor I J C covers D F s f j
      (globalDeckChange J D newbase k i j z)
      (fun a=> fderiv ℝ (globalDeckChange J D newbase k i j) z (v a))=
    signedTransport x d S hS hAb anchor D26 k
      (localField x d S hS hAb anchor I J C covers D F s f i z v) := by
  let G := globalDeckChange J D newbase k i j
  have hp := inverse_deck J D newbase k i j z hz
  have hd := inverse_deck_derivative J D newbase k i j z hz
  have hv : (fun a=> mfderiv 𝓘(ℝ,NativeE m) J (D j).symm (G z)
      (fderiv ℝ G z (v a)))=
      (fun a=> mfderiv J J (newbase k) ((D i).symm z)
        (mfderiv 𝓘(ℝ,NativeE m) J (D i).symm z (v a))) := by
    funext a
    exact congrArg (fun L=> L (v a)) hd
  change f ((D j).symm (G z)) •
      pointTensor x d S hS hAb anchor I J C covers F s ((D j).symm (G z))
        (fun a=> mfderiv 𝓘(ℝ,NativeE m) J (D j).symm (G z) (fderiv ℝ G z (v a)))=_
  rw [hv,hp,hscalar]
  by_cases h : (D i).symm z∈F.source
  · rw [pointTensor_signed x d S hS hAb anchor D26 I J C covers F base newbase
      hsource hF s hs k ((D i).symm z) h]
    exact (map_smul (signedTransport x d S hS hAb anchor D26 k) (f ((D i).symm z)) _).symm
  · have hf : f ((D i).symm z)=0 :=
      image_eq_zero_of_notMem_tsupport (fun ht=> h (hsupport ht))
    simp only [hf,zero_smul,localField,ContinuousMultilinearMap.smul_apply,map_zero]

include hsource hF hs hsupport hscalar in
theorem family_signed (k : ZMod n) (i j : κ) (z : NativeE m)
    (hz : z∈(globalDeckChange J D newbase k i j).source) (v : Fin q→ NativeE m) :
    family x d S hS hAb anchor I J C covers D F s f j
      (globalDeckChange J D newbase k i j z)
      (fun a=> fderiv ℝ (globalDeckChange J D newbase k i j) z (v a))=
    signedTransport x d S hS hAb anchor D26 k
      (family x d S hS hAb anchor I J C covers D F s f i z v) := by
  erw [family_read x d S hS hAb anchor I J C covers D F s f j _ ((D j).map_source hz.2),
    family_read x d S hS hAb anchor I J C covers D F s f i z hz.1.1]
  exact localField_signed x d S hS hAb anchor D26 I J C covers D F base newbase
    hsource hF s hs f hsupport hscalar k i j z hz v

include hsource hF hs hscalar in
theorem core_signed (hf : ContMDiff J 𝓘(ℝ) ∞ f)
    (K : Set N) (hK : IsCompact K)
    (hzero : ∀j z,z∈(D j).target→ (D j).symm z∉K→
      localField x d S hS hAb anchor I J C covers D F s f j z=0) :
    OrderedSigned x d S hS hAb anchor D26 J D newcovers newbase
      (core x d S hS hAb anchor I J C covers D newcovers F s f hf hsupport K hK hzero) :=
  family_signed x d S hS hAb anchor D26 I J C covers D F base newbase
    hsource hF s hs f hsupport hscalar

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationPartialCopy
