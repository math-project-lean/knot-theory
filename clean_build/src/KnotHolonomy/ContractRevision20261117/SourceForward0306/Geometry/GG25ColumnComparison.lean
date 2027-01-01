import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Axis
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport Geometry.GG16 Geometry.GG24Overlap
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry

local instance : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d)
  (z : Model 4) (hz : z∈actualStrictTail S p)


/-- The coefficient compared with the ACTUAL full native flat frame. G is an
internal future GG24 column, required to solve the SAME B equation; no constant
transition or extension equality is assumed. -/
def nativeColumnGram (G : Model 4 → AdjointModel) (a : AdjointModel) (x : Model 4) : ℝ :=
  inner ℝ (actualLocalColourField S hS p z x a) (G x)

theorem nativeColumnGram_hasFDerivAt_zero
    (U : Set (Model 4)) (hopen : IsOpen U)
    (hU : U ⊆ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (G : Model 4 → AdjointModel) (hG : ContDiffOn ℝ ∞ G U)
    (hparallel : ∀ x∈U, ∀ v : Model 4,
      fderiv ℝ G x v + actualReferenceCoverCoefficients S hS p x v (G x)=0)
    (a : AdjointModel) (x : Model 4) (hx : x∈U) :
    HasFDerivAt (𝕜:=ℝ) (nativeColumnGram S hS p z G a) 0 x := by
  have hxz := actualFlatMetricBox_in_metric S hS hAb p z hz (hU hx)
  have hF := ((actualLocalColourField_smooth S hS p z hz.1).contDiffAt
    ((GG14Data.ofActual S hS p z hz.1).native_open.mem_nhds hxz)).differentiableAt (by simp)
  have hg := (hG.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)
  have hfa := hF.hasFDerivAt.clm_apply (hasFDerivAt_const a x)
  have hi := hfa.inner ℝ hg.hasFDerivAt
  change HasFDerivAt (𝕜:=ℝ) (fun y => inner ℝ (actualLocalColourField S hS p z y a) (G y)) 0 x
  convert hi using 1
  ext v
  have hp := actualFlatMetricField_parallel S hS hAb p z hz x (hU hx) v
  have hpa := congrArg (fun L : ActualModelEnd => L a) hp
  change fderiv ℝ (actualLocalColourField S hS p z) x v a+
    actualReferenceCoverCoefficients S hS p x v (actualLocalColourField S hS p z x a)=0 at hpa
  have hd1 := eq_neg_of_add_eq_zero_left hpa
  have hd2 := eq_neg_of_add_eq_zero_left (hparallel x hx v)
  have hs := actualReferenceCoverCoefficients_skew S hS p x
    ((GG14Data.ofActual S hS p z hz.1).native_source hxz) v
    (actualLocalColourField S hS p z x a) (G x)
  simp at hs
  simp [fderivInnerCLM_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    hd1,hd2,inner_neg_left,inner_neg_right] <;> linarith

#print axioms nativeColumnGram_hasFDerivAt_zero

theorem nativeColumnGram_constant
    (U : Set (Model 4)) (hopen : IsOpen U) (hconn : IsPreconnected U)
    (hU : U ⊆ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (G : Model 4 → AdjointModel) (hG : ContDiffOn ℝ ∞ G U)
    (hparallel : ∀ x∈U, ∀ v : Model 4,
      fderiv ℝ G x v + actualReferenceCoverCoefficients S hS p x v (G x)=0)
    (a : AdjointModel) (x y : Model 4) (hx : x∈U) (hy : y∈U) :
    nativeColumnGram S hS p z G a x=nativeColumnGram S hS p z G a y := by
  apply hopen.is_const_of_fderiv_eq_zero (𝕜:=ℝ) hconn
  · intro q hq
    exact (nativeColumnGram_hasFDerivAt_zero S hS hAb p z hz U hopen hU G hG hparallel a q hq).differentiableAt.differentiableWithinAt
  · intro q hq
    exact (nativeColumnGram_hasFDerivAt_zero S hS hAb p z hz U hopen hU G hG hparallel a q hq).fderiv
  · exact hx
  · exact hy

theorem actualNativeColumnComparison_constant
    (U : Set (Model 4)) (hopen : IsOpen U) (hconn : IsPreconnected U)
    (hU : U ⊆ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (G : Model 4 → AdjointModel) (hG : ContDiffOn ℝ ∞ G U)
    (hparallel : ∀ x∈U, ∀ v : Model 4,
      fderiv ℝ G x v + actualReferenceCoverCoefficients S hS p x v (G x)=0)
    (x y : Model 4) (hx : x∈U) (hy : y∈U) :
    (actualFlatMetricFrame S hS hAb p z hz x (hU hx)).symm (G x)=
      (actualFlatMetricFrame S hS hAb p z hz y (hU hy)).symm (G y) := by
  apply ext_inner_left ℝ
  intro a
  let ex := actualFlatMetricFrame S hS hAb p z hz x (hU hx)
  let ey := actualFlatMetricFrame S hS hAb p z hz y (hU hy)
  have hxx := ex.inner_map_map a (ex.symm (G x))
  have hyy := ey.inner_map_map a (ey.symm (G y))
  rw [ex.apply_symm_apply] at hxx
  rw [ey.apply_symm_apply] at hyy
  exact hxx.symm.trans ((nativeColumnGram_constant S hS hAb p z hz U hopen hconn hU G hG hparallel a x y hx hy).trans hyy)

def actualComparedColumnExtension
    (G : Model 4 → AdjointModel) (x0 : Model 4)
    (hx0 : x0∈fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (x : Model 4) : AdjointModel :=
  actualLocalColourField S hS p z x
    ((actualFlatMetricFrame S hS hAb p z hz x0 hx0).symm (G x0))

theorem actualComparedColumnExtension_eq
    (U : Set (Model 4)) (hopen : IsOpen U) (hconn : IsPreconnected U)
    (hU : U ⊆ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (G : Model 4 → AdjointModel) (hG : ContDiffOn ℝ ∞ G U)
    (hparallel : ∀ x∈U, ∀ v : Model 4,
      fderiv ℝ G x v + actualReferenceCoverCoefficients S hS p x v (G x)=0)
    (x0 : Model 4) (hx0 : x0∈U) :
    EqOn G (actualComparedColumnExtension S hS hAb p z hz G x0 (hU hx0)) U := by
  intro x hx
  have hc := actualNativeColumnComparison_constant S hS hAb p z hz U hopen hconn hU G hG hparallel x x0 hx hx0
  change G x=actualFlatMetricFrame S hS hAb p z hz x (hU hx)
    ((actualFlatMetricFrame S hS hAb p z hz x0 (hU hx0)).symm (G x0))
  rw [← hc,LinearIsometryEquiv.apply_symm_apply]

theorem actualComparedColumnExtension_smooth
    (G : Model 4 → AdjointModel) (x0 : Model 4)
    (hx0 : x0∈fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz)) :
    ContDiffOn ℝ ∞ (actualComparedColumnExtension S hS hAb p z hz G x0 hx0)
      (fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz)) :=
  ((actualLocalColourField_smooth S hS p z hz.1).mono
    (actualFlatMetricBox_in_metric S hS hAb p z hz)).clm_apply contDiffOn_const

#print axioms nativeColumnGram_constant
#print axioms actualNativeColumnComparison_constant
#print axioms actualComparedColumnExtension_eq
#print axioms actualComparedColumnExtension_smooth

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Axis
