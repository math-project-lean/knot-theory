import P043CoreCapCylinderSignedTransport
import P043RotationAlternatingLinear


/-! The paired partial copy as an actual linear map on genuine alternating
two-form cores. On every real posting chart it is exactly the original
two-slot pullback, with no projection error. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderAlternatingTransport
universe u v w r w' r'

section Generic
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (V : A.Chart→Type v) [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (Ro : NativeOrderedTensorData A V B 2)
  (Ra : NativeAlternatingTensorData A V B 2)

def alternatingLinear :
    NativeCompactCore.Core A (fun i=>NativeOrdered A.dimension 2 (V i)) Ro.toNativeLinearTransport →ₗ[ℝ]
    NativeCompactCore.Core A (fun i=>NativeAlternating A.dimension 2 (V i)) Ra.toNativeLinearTransport :=
  P043RotationAlternatingLinear.linear A V B Ro Ra

theorem alternatingLinear_read (s) (i : A.Chart) (z : A.Model) :
    (alternatingLinear A V B Ro Ra s).val i z=P043AlternatingTwoProjection.project (s.val i z) := rfl
end Generic

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates P043RotationPartialCopy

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
  (f : N→ℝ) (g : M→ℝ)
  (hfs : ContMDiff J 𝓘(ℝ) ∞ f) (hf : tsupport f⊆F.source)
  (hg : tsupport g⊆F.target) (hmatch : ∀p∈F.source,f p=g (F p))

local notation "A" => ofDiffeomorphicCover I C covers
local notation "A'" => ofDiffeomorphicCover J D newcovers
local notation "V" => nativeFibres x d S hS hAb anchor A
local notation "V'" => nativeFibres x d S hS hAb anchor A'
local notation "B" => nativeCoefficients x d S hS hAb anchor A
local notation "B'" => nativeCoefficients x d S hS hAb anchor A'
local notation "Ra" => nativeAlternating x d S hS hAb anchor A 2
local notation "Ra'" => nativeAlternating x d S hS hAb anchor A' 2
local notation "Ro" => nativeOrdered x d S hS hAb anchor A 2
local notation "Ro'" => nativeOrdered x d S hS hAb anchor A' 2
local notation "AC" => ActualNativeCores.TwoForm A V B Ra
local notation "AC'" => ActualNativeCores.TwoForm A' V' B' Ra'

def pairedAlternating : AC →ₗ[ℝ] AC' :=
  (alternatingLinear A' V' B' Ro' Ra').comp
    ((pairedLinear x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch).comp
      (NativeTargetJets.alternatingCoreToOrdered Ra Ro))

theorem paired_read (s : AC) (i : ι) (j : κ) (z : NativeE m)
    (hz : z∈(chartMap I J C D F i j).source) :
    (pairedAlternating x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch s).val j z=
      f ((D j).symm z) • (s.val i (chartMap I J C D F i j z)).compContinuousLinearMap
        (fderiv ℝ (chartMap I J C D F i j) z) := by
  let T := f ((D j).symm z) • (s.val i (chartMap I J C D F i j z)).compContinuousLinearMap
    (fderiv ℝ (chartMap I J C D F i j) z)
  have he :
      (pairedLinear x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch
        (NativeTargetJets.alternatingCoreToOrdered Ra Ro s)).val j z=T.toContinuousMultilinearMap := by
    apply ContinuousMultilinearMap.ext
    intro v
    change family x d S hS hAb anchor I J C covers D F
      (NativeTargetJets.alternatingCoreToOrdered Ra Ro s) f j z v=T v
    rw [family_read x d S hS hAb anchor I J C covers D F _ f j z hz.1]
    exact localField_chart x d S hS hAb anchor I J C covers D F
      (NativeTargetJets.alternatingCoreToOrdered Ra Ro s) f i j z hz v
  change P043AlternatingTwoProjection.project
    ((pairedLinear x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch
      (NativeTargetJets.alternatingCoreToOrdered Ra Ro s)).val j z)=T
  rw [he]
  exact P043AlternatingTwoProjection.project_alternating T

theorem paired_zero (s : AC) (j : κ) (z : NativeE m) (hz : z∈(D j).target)
    (hfzero : f ((D j).symm z)=0) :
    (pairedAlternating x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch s).val j z=0 := by
  change P043AlternatingTwoProjection.continuousLinear
    (family x d S hS hAb anchor I J C covers D F
      (NativeTargetJets.alternatingCoreToOrdered Ra Ro s) f j z)=0
  have hzero : localField x d S hS hAb anchor I J C covers D F
      (NativeTargetJets.alternatingCoreToOrdered Ra Ro s) f j z=0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    change f ((D j).symm z) • _=(0 : InitialFibre x d S hS hAb anchor)
    rw [hfzero]
    exact zero_smul ℝ _
  rw [family_read x d S hS hAb anchor I J C covers D F _ f j z hz,hzero]
  exact map_zero _

theorem paired_inclusion (s : AC) :
    NativeTargetJets.alternatingCoreToOrdered Ra' Ro'
      (pairedAlternating x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch s)=
    pairedLinear x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch
      (NativeTargetJets.alternatingCoreToOrdered Ra Ro s) := by
  apply NativeCompactCore.ext
  intro j z
  by_cases hz : z∈(D j).target
  · by_cases hfzero : f ((D j).symm z)=0
    · have hp := paired_zero x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch s j z hz hfzero
      change ((pairedAlternating x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch s).val j z).toContinuousMultilinearMap = _
      rw [hp]
      change (0 : NativeOrdered m 2 (InitialFibre x d S hS hAb anchor))=
        family x d S hS hAb anchor I J C covers D F
          (NativeTargetJets.alternatingCoreToOrdered Ra Ro s) f j z
      rw [family_read x d S hS hAb anchor I J C covers D F _ f j z hz]
      symm
      apply ContinuousMultilinearMap.ext
      intro v
      change f ((D j).symm z) • _=(0 : InitialFibre x d S hS hAb anchor)
      rw [hfzero]
      exact zero_smul ℝ _
    · obtain ⟨i,hi⟩ := covers (F ((D j).symm z))
      have hchart : z∈(chartMap I J C D F i j).source := ⟨hz,hf (subset_tsupport _ hfzero),hi⟩
      change ((pairedAlternating x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch s).val j z).toContinuousMultilinearMap = _
      rw [paired_read x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch s i j z hchart]
      apply ContinuousMultilinearMap.ext
      intro v
      change _=family x d S hS hAb anchor I J C covers D F
        (NativeTargetJets.alternatingCoreToOrdered Ra Ro s) f j z v
      rw [family_read x d S hS hAb anchor I J C covers D F _ f j z hz]
      exact (localField_chart x d S hS hAb anchor I J C covers D F
        (NativeTargetJets.alternatingCoreToOrdered Ra Ro s) f i j z hchart v).symm
  · have ho := (pairedLinear x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch
      (NativeTargetJets.alternatingCoreToOrdered Ra Ro s)).property.2.2.2 j z hz
    have ha := (pairedAlternating x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch s).property.2.2.2 j z hz
    change ((pairedAlternating x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch s).val j z).toContinuousMultilinearMap = _
    rw [ha,ho]
    rfl

#print axioms pairedAlternating
#print axioms paired_read
#print axioms paired_inclusion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderAlternatingTransport
