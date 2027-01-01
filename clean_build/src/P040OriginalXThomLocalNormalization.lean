import P040OriginalXNormalLogDerivative
import P040DG03NormalPointDerivative
import P040DG03RationalDerivative

universe uRaw36

/-! The same original-X normal fibre and its actual DG02 logarithm. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8000
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110 SourceEndpointContracts
open SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open DG01 DG01.RationalCap DG07 P040DG03 Geometry.GP02
attribute [local instance] GP031045V2.quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "XX" => ActualTwoCapAttachment x d raw.completion
local notation "I4" => 𝓘(ℝ,E4)
local instance : ChartedSpace E4 XX := (actualGP02 x d n raw).ordinaryCharts
local instance : IsManifold I4 ∞ XX := (actualGP02 x d n raw).ordinaryManifold
local instance : T2Space XX := (actualGP02 x d n raw).hausdorff
local instance : CompactSpace XX := (actualGP02 x d n raw).compact

variable (e : originalXTop x d n raw → OpenPartialHomeomorph (originalXTop x d n raw) E4)
variable (ec : ∀ p, p ∈ (e p).source)
variable (G : NormalFiberGeometry (originalXTop x d n raw) e (originalXTube x d n raw))

include ec in
theorem originalXNormalPoint_hasMFDerivAt (p : originalXTop x d n raw)
    (L : E4 ≃L[ℝ] E4)
    (hL : HasMFDerivAt 𝓘(ℝ,E4) I4 (e p).symm (e p p) L.toContinuousLinearMap) :
    HasMFDerivAt 𝓘(ℝ,E4) I4
      (normalPoint (originalXTop x d n raw) e p (G.radius p)) 0
      (L.toContinuousLinearMap.comp (G.radius p • ContinuousLinearMap.id ℝ E4)) := by
  let c := normalCoordinate (originalXTop x d n raw) e p (G.radius p)
  have c0 : c 0 = e p p := by
    change e p p + G.radius p • PD06.clamped4 0 = e p p
    rw [(clamped4_eq_zero_iff 0).mpr rfl,smul_zero,add_zero]
  have hc : HasFDerivAt c (G.radius p • ContinuousLinearMap.id ℝ E4) 0 :=
    (clamped4_hasFDerivAt.const_smul (G.radius p)).const_add (e p p)
  have hh : HasMFDerivAt 𝓘(ℝ,E4) I4 (e p).symm (c 0) L.toContinuousLinearMap := by
    rw [c0]
    exact hL
  exact hh.comp 0 hc.hasMFDerivAt

def originalXCorrectedNormalLog (p : originalXTop x d n raw)
    (L : E4 ≃L[ℝ] E4) : C(E4,E4) where
  toFun v := L.symm (originalXNormalLog x d n raw e G p v)
  continuous_toFun := L.symm.continuous.comp (originalXNormalLog x d n raw e G p).continuous

include ec in
theorem originalXCorrectedNormalLog_zero (p : originalXTop x d n raw)
    (L : E4 ≃L[ℝ] E4) :
    originalXCorrectedNormalLog x d n raw e G p L 0 = 0 := by
  change L.symm (originalXNormalLog x d n raw e G p 0) = 0
  rw [originalXNormalLog_zero x d n raw e ec G p,map_zero]

theorem originalXCorrectedNormalLog_avoids (p : originalXTop x d n raw)
    (L : E4 ≃L[ℝ] E4) :
    MapsTo (originalXCorrectedNormalLog x d n raw e G p L) ({(0:E4)}ᶜ) ({(0:E4)}ᶜ) := by
  intro v hv hf
  apply originalXNormalLog_avoids x d n raw e G p hv
  exact L.symm.injective (hf.trans (map_zero _).symm)

def originalXCorrectedNormalLogPair (p : originalXTop x d n raw)
    (L : E4 ≃L[ℝ] E4) :
    SourceCapSmallConePair.ambientFourPuncturedPair ⟶ SourceCapSmallConePair.ambientFourPuncturedPair :=
  TopPair.ofSubsetMap (TopCat.ofHom (originalXCorrectedNormalLog x d n raw e G p L))
    (originalXCorrectedNormalLog_avoids x d n raw e G p L)

include ec in
theorem originalXCorrectedNormalLogPair_cohomology (p : originalXTop x d n raw)
    (L : E4 ≃L[ℝ] E4)
    (hL : HasMFDerivAt 𝓘(ℝ,E4) I4 (e p).symm (e p p) L.toContinuousLinearMap) :
    TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
      (originalXCorrectedNormalLogPair x d n raw e G p L) 4 = 𝟙 _ := by
  let A : E4 →L[ℝ] E4 := G.radius p • ContinuousLinearMap.id ℝ E4
  have hApos : 0 < A.det := by
    change 0 < LinearMap.det (G.radius p • (ContinuousLinearMap.id ℝ E4).toLinearMap)
    rw [LinearMap.det_smul]
    simpa using pow_pos (G.radius_pos p) (Module.finrank ℝ E4)
  let A' : E4 ≃L[ℝ] E4 := A.toContinuousLinearEquivOfDetNeZero (ne_of_gt hApos)
  have hA' : A'.toContinuousLinearMap = A :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero A (ne_of_gt hApos)
  have hγ := originalXNormalPoint_hasMFDerivAt x d n raw e ec G p L hL
  have hl := originalXNormalLog_hasFDerivAt x d n raw e ec G p
    (L.toContinuousLinearMap.comp A) hγ
  have hd : HasFDerivAt (originalXCorrectedNormalLog x d n raw e G p L)
      A'.toContinuousLinearMap 0 := by
    have h : HasFDerivAt (fun v : E4 => L.symm (originalXNormalLog x d n raw e G p v))
        (L.symm.toContinuousLinearMap.comp (L.toContinuousLinearMap.comp A)) (0:E4) :=
      HasFDerivAt.comp (𝕜:=ℝ) (E:=E4) (F:=E4) (G:=E4) (0:E4)
        (L.symm.toContinuousLinearMap.hasFDerivAt) hl
    have he : L.symm.toContinuousLinearMap.comp (L.toContinuousLinearMap.comp A) = A := by
      apply ContinuousLinearMap.ext
      intro v
      exact L.symm_apply_apply _
    rw [he,←hA'] at h
    exact h
  exact (rationalCohomologyMap_eq_derivative (originalXCorrectedNormalLog x d n raw e G p L)
    A' (originalXCorrectedNormalLog_zero x d n raw e ec G p L) hd
    (originalXCorrectedNormalLog_avoids x d n raw e G p L) 4).trans
      (SourcePositiveLinearCohomology.positive_equiv_relativeCohomology _ (by simpa [hA'] using hApos) 4)

theorem originalXNormalLog_corrected_pair (p : originalXTop x d n raw)
    (L : E4 ≃L[ℝ] E4) :
    originalXNormalLogPair x d n raw e G p ≫ L.symm.complZeroPairIso.hom =
      originalXCorrectedNormalLogPair x d n raw e G p L := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro v
  rfl

include ec in
theorem originalXNormalFiber_class_of_positiveChart (p : originalXTop x d n raw)
    (L : E4 ≃L[ℝ] E4)
    (hL : HasMFDerivAt 𝓘(ℝ,E4) I4 (e p).symm (e p p) L.toContinuousLinearMap)
    (positive : positiveQuotientFrame x d raw.completion p
      (fun i => L (EuclideanSpace.basisFun (Fin 4) ℝ i))) :
    (TopPair.singularCohomologyMap (normalFiberPair (originalXTop x d n raw) e G p) 4).hom
      (originalXTubeThomClass x d n raw) = AD08.normalizedClass AD08.retainedCocycle := by
  rw [originalXNormalFiber_class_log]
  have hor := originalXPhysicalOrientation_positive_coordinates x d n raw p L positive
  rw [originalXTangentClass_positive_coordinates x d n raw p L.symm hor]
  have h := congrArg
    (fun f => TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff) f 4)
    (originalXNormalLog_corrected_pair x d n raw e G p L)
  rw [TopPair.singularCohomologyMap_comp,
    originalXCorrectedNormalLogPair_cohomology x d n raw e ec G p L hL] at h
  exact ConcreteCategory.congr_hom h (AD08.normalizedClass AD08.retainedCocycle)

#print axioms originalXNormalPoint_hasMFDerivAt
#print axioms originalXCorrectedNormalLogPair_cohomology
#print axioms originalXNormalFiber_class_of_positiveChart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
