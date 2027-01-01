import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16Data
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Overlap
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport Geometry.GG16
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
local instance : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d)
  (z w : Model 4) (hz : z∈actualStrictTail S p) (hw : w∈actualStrictTail S p)

def actualFrameOverlap : Set (Model 4) :=
  fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz) ∩
  fixedNativeBox w (actualFlatMetricRadius S hS hAb p w hw)

def actualOverlapGram (a b : AdjointModel) (x : Model 4) : ℝ :=
  inner ℝ (actualLocalColourField S hS p z x a) (actualLocalColourField S hS p w x b)

theorem actualOverlapGram_hasFDerivAt (a b : AdjointModel) (x : Model 4)
    (hx : x∈actualFrameOverlap S hS hAb p z w hz hw) :
    HasFDerivAt (𝕜 := ℝ) (actualOverlapGram S hS p z w a b) 0 x := by
  have hxz := actualFlatMetricBox_in_metric S hS hAb p z hz hx.1
  have hxw := actualFlatMetricBox_in_metric S hS hAb p w hw hx.2
  have hFz := ((actualLocalColourField_smooth S hS p z hz.1).contDiffAt
    ((GG14Data.ofActual S hS p z hz.1).native_open.mem_nhds hxz)).differentiableAt (by simp)
  have hFw := ((actualLocalColourField_smooth S hS p w hw.1).contDiffAt
    ((GG14Data.ofActual S hS p w hw.1).native_open.mem_nhds hxw)).differentiableAt (by simp)
  have hza := hFz.hasFDerivAt.clm_apply (hasFDerivAt_const a x)
  have hwb := hFw.hasFDerivAt.clm_apply (hasFDerivAt_const b x)
  have hi := hza.inner ℝ hwb
  change HasFDerivAt (𝕜 := ℝ) (fun y => inner ℝ (actualLocalColourField S hS p z y a)
    (actualLocalColourField S hS p w y b)) 0 x
  convert hi using 1
  ext v
  have hpz := actualFlatMetricField_parallel S hS hAb p z hz x hx.1 v
  have hpw := actualFlatMetricField_parallel S hS hAb p w hw x hx.2 v
  have hez := congrArg (fun L : ActualModelEnd => L a) hpz
  have hew := congrArg (fun L : ActualModelEnd => L b) hpw
  change fderiv ℝ (actualLocalColourField S hS p z) x v a+
    actualReferenceCoverCoefficients S hS p x v (actualLocalColourField S hS p z x a)=0 at hez
  change fderiv ℝ (actualLocalColourField S hS p w) x v b+
    actualReferenceCoverCoefficients S hS p x v (actualLocalColourField S hS p w x b)=0 at hew
  have hd1 := eq_neg_of_add_eq_zero_left hez
  have hd2 := eq_neg_of_add_eq_zero_left hew
  have hs := actualReferenceCoverCoefficients_skew S hS p x
    ((GG14Data.ofActual S hS p z hz.1).native_source hxz) v
    (actualLocalColourField S hS p z x a) (actualLocalColourField S hS p w x b)
  simp at hs
  simp [fderivInnerCLM_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    hd1,hd2,inner_neg_left,inner_neg_right] <;> linarith

theorem actualOverlapGram_constant (a b : AdjointModel) (x y : Model 4)
    (hx : x∈actualFrameOverlap S hS hAb p z w hz hw)
    (hy : y∈actualFrameOverlap S hS hAb p z w hz hw) :
    actualOverlapGram S hS p z w a b x=actualOverlapGram S hS p z w a b y := by
  have hconv : Convex ℝ (actualFrameOverlap S hS hAb p z w hz hw) :=
    (fixedNativeBox_convex z _).inter (fixedNativeBox_convex w _)
  have hopen : IsOpen (actualFrameOverlap S hS hAb p z w hz hw) :=
    (fixedNativeBox_isOpen z _).inter (fixedNativeBox_isOpen w _)
  apply hconv.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
  · intro q hq
    exact (actualOverlapGram_hasFDerivAt S hS hAb p z w hz hw a b q hq).differentiableAt.differentiableWithinAt
  · intro q hq
    rw [fderivWithin_of_isOpen hopen hq,
      (actualOverlapGram_hasFDerivAt S hS hAb p z w hz hw a b q hq).fderiv]
  · exact hx
  · exact hy

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Overlap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Overlap.actualOverlapGram_hasFDerivAt
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Overlap.actualOverlapGram_constant
