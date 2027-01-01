import P043CoreCapCylinderHodgeCover
import P043CoreCapCylinderPositiveHodge

/-! A genuine scalar-plus-self-dual core copy, assembled from an actual
paired cutoff and pointwise geometric isometries of its native charts.
The concrete cap/cylinder callers supply these isometries internally. -/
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

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderTargetTransport
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037Hodge P037BandFields
open P043RotationNativeCoordinates P043RotationPartialCopy
open P043CoreCapCylinderAlternatingTransport

universe u v w r w' r'
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M N ι κ : Type v} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  {E' : Type w'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type r'} [TopologicalSpace H'] [ChartedSpace H' N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (D : κ→PartialDiffeomorph J 𝓘(ℝ,NativeE 4) N (NativeE 4) ∞)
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
local notation "R0" => nativeOrdered x d S hS hAb anchor A 0
local notation "R0'" => nativeOrdered x d S hS hAb anchor A' 0
local notation "AC" => ActualNativeCores.TwoForm A V B Ra
local notation "AC'" => ActualNativeCores.TwoForm A' V' B' Ra'
local notation "alt" => pairedAlternating x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch

variable (gin : NativeMetricData (ofDiffeomorphicCover I C covers))
  (gout : NativeMetricData (ofDiffeomorphicCover J D newcovers))
  (Lout : NativeAtlasLaws (ofDiffeomorphicCover J D newcovers))

def Matched : Prop := ∀p,f p≠0→∃(i : ι) (j : κ) (T : NativeE 4≃L[ℝ]NativeE 4),
  p∈(D j).source ∧ F p∈(C i).source ∧
  fderiv ℝ (chartMap I J C D F i j) (D j p)=T.toContinuousLinearMap ∧
  (∀v w,gin.tensor i (C i (F p)) (T v) (T w)=gout.tensor j (D j p) v w) ∧
  0<T.toLinearMap.det

variable (matched : Matched I J C covers D newcovers F f gin gout)

include matched in
theorem at_matched (s : AC)
    (hs : ∀i z,z∈(C i).target→calibratedHodge nativeBasis (gin.tensor i z) 1 (s.val i z)=s.val i z)
    (p : N) (hfp : f p≠0) :
    ∃j,p∈(D j).source ∧ calibratedHodge nativeBasis (gout.tensor j (D j p)) 1
      ((alt s).val j (D j p))=(alt s).val j (D j p) := by
  obtain ⟨i,j,T,hj,hi,hder,hmetric,hpos⟩ := matched p hfp
  have hsource : p∈F.source := hf (subset_tsupport _ hfp)
  have hchart : D j p∈(chartMap I J C D F i j).source := by
    refine ⟨(D j).map_source hj,?_⟩
    change (D j).symm (D j p)∈F.source ∧ F ((D j).symm (D j p))∈(C i).source
    exact (congrArg (fun q : N=>q∈F.source ∧ F q∈(C i).source)
      ((D j).left_inv hj)).mpr ⟨hsource,hi⟩
  have hval : chartMap I J C D F i j (D j p)=C i (F p) := by
    change C i (F ((D j).symm (D j p)))=C i (F p)
    exact congrArg (fun q : N=>C i (F q)) ((D j).left_inv hj)
  have hread := paired_read x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch s i j
    (D j p) hchart
  have hfval : f ((D j).symm (D j p))=f p := congrArg f ((D j).left_inv hj)
  rw [hfval,hval,hder] at hread
  have hsd := P043CoreCapCylinderPositiveHodge.isometry_selfDual
    (gout.tensor j (D j p)) (gin.tensor i (C i (F p))) T hpos hmetric
    (s.val i (C i (F p))) (hs i (C i (F p)) ((C i).map_source hi)) (f p)
  rw [←hread] at hsd
  exact ⟨j,hj,hsd⟩

include matched Lout in
theorem selfDual (s : AC)
    (hs : ∀i z,z∈(C i).target→calibratedHodge nativeBasis (gin.tensor i z) 1 (s.val i z)=s.val i z) :
    ∀j z,z∈(D j).target→calibratedHodge nativeBasis (gout.tensor j z) 1 ((alt s).val j z)=(alt s).val j z := by
  apply P043CoreCapCylinderHodgeCover.on_cover x d S hS hAb anchor J D newcovers Lout gout (alt s)
  intro p
  by_cases hzero : f p=0
  · obtain ⟨j,hj⟩ := newcovers p
    have hh := paired_zero x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch s j
      (D j p) ((D j).map_source hj) (by
        exact (congrArg f ((D j).left_inv hj)).trans hzero)
    refine ⟨j,hj,?_⟩
    rw [hh,←P039CalibratedHodge.starOperator_actual nativeBasis
      (InitialFibre x d S hS hAb anchor) (gout.tensor j (D j p)) 0,map_zero]
  · exact at_matched x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch gin gout
      matched s hs p hzero

local notation "Hin" => P039ActualCapHodge.nativeData x d S hS hAb anchor A gin nativeBasis
local notation "Hout" => P039ActualCapHodge.nativeData x d S hS hAb anchor A' gout nativeBasis
local notation "TI" => ActualNativeCores.Target A V B Ra Hin R0
local notation "TO" => ActualNativeCores.Target A' V' B' Ra' Hout R0'

include matched in
def linear : TI →ₗ[ℝ] TO where
  toFun s := ⟨pairedLinear x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch s.1,
    ⟨alt s.2.val,by
      intro j z hz
      rw [P039ActualCapHodge.nativeData_actual]
      exact selfDual x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch gin gout Lout
        matched s.2.val (fun i w hw=>by
          have hi := s.2.property i w hw
          rw [P039ActualCapHodge.nativeData_actual] at hi
          exact hi) j z hz⟩⟩
  map_add' s t := by
    apply Prod.ext
    · exact map_add _ s.1 t.1
    · apply Subtype.ext
      exact map_add alt s.2.val t.2.val
  map_smul' c s := by
    apply Prod.ext
    · exact LinearMap.map_smul
        (pairedLinear x d S hS hAb anchor I J C covers D newcovers F f g hfs hf hg hmatch) c s.1
    · apply Subtype.ext
      exact LinearMap.map_smul alt c s.2.val

#print axioms selfDual
#print axioms linear
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderTargetTransport
