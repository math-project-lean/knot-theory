import P040DG03NormalPointDerivative
import P040DG03RationalDerivative

universe uRaw36

/-! The original positive normal fibre pulls the same native DG02 tube
Thom class back to the literal normalized AD08 class, with no new input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GC01 GC02 DG01 DG01.RationalCap DG07 PD07Reentry1056
private theorem cohomology_degree_cast_compare {P Q Z : TopPair.{0}} (f : Z ⟶ P) (g : Z ⟶ Q)
    {r s : ℕ} (hrs : r=s)
    (a : P.singularCohomology coeff ℚ coeff r) (b : Q.singularCohomology coeff ℚ coeff s)
    (h : (TopPair.singularCohomologyMap f r).hom a =
      (TopPair.singularCohomologyMap g r).hom
        (cast (congrArg (fun j => (Q.singularCohomology coeff ℚ coeff j : Type)) hrs.symm) b)) :
    (TopPair.singularCohomologyMap f s).hom
      (cast (congrArg (fun j => (P.singularCohomology coeff ℚ coeff j : Type)) hrs) a) =
      (TopPair.singularCohomologyMap g s).hom b := by
  subst s
  exact h

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local instance originalFiberAtlas : ChartedSpace DoubleCoordinates (ActualAuxiliaryDouble x d n hn) :=
  (actualGC01Data x d n hn).atlas
local instance originalFiberManifold : IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn) :=
  originalDoubleManifold x d n hn
local instance originalFiberCompact : CompactSpace (ActualAuxiliaryDouble x d n hn) :=
  actualAuxiliaryDouble_compact x d n hn
local instance originalFiberT2 : T2Space (ActualAuxiliaryDouble x d n hn) :=
  actualAuxiliaryDouble_hausdorff x d n hn

lemma originalDoubleTangentClass_corrected_fiber (p : doubleTop x d n hn) :
    (TopPair.singularCohomologyMap
      (TauCeti.fiberThomPairMap DoubleCoordinates (TangentSpace DoubleModel) p) 4).hom
        (originalDoubleTangentClass x d n hn) =
    (TopPair.singularCohomologyMap (originalChartAtPositiveLinear x d n hn p).complZeroPairIso.hom 4).hom
      (AD08.normalizedClass AD08.retainedCocycle) := by
  have h := originalDoubleTangentClass_positive_coordinates x d n hn p
    (originalChartAtCorrection x d n hn p) (originalDoubleCorrectedOrientationAt x d n hn p)
  have hr : Module.finrank ℝ DoubleCoordinates = 4 := by
    simp [DoubleCoordinates,Module.finrank_prod]
  have h4 : (TopPair.singularCohomologyMap
      (TauCeti.fiberThomPairMap DoubleCoordinates (TangentSpace DoubleModel) p) 4).hom
        (originalDoubleTangentClass x d n hn) =
      (TopPair.singularCohomologyMap (originalChartAtCorrection x d n hn p).complZeroPairIso.hom 4).hom
        originalRawModelClass := by
    exact cohomology_degree_cast_compare _ _ hr
      (originalDoubleTangentClassAtRank x d n hn) originalRawModelClass h
  rw [h4]
  unfold originalChartAtPositiveLinear
  rw [ContinuousLinearEquiv.complZeroPairIso_trans,CategoryTheory.Iso.trans_hom,
    TopPair.singularCohomologyMap_comp]
  rfl

variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
variable (G : OriginalNormalFiberGeometry x d n hn (originalTube x d n hn raw))

def originalCorrectedNormalLog (p : doubleTop x d n hn) : C(E4,E4) where
  toFun v := originalChartAtPositiveLinear x d n hn p (originalNormalLog x d n hn raw G p v)
  continuous_toFun := (originalChartAtPositiveLinear x d n hn p).continuous.comp
    (originalNormalLog x d n hn raw G p).continuous

lemma originalCorrectedNormalLog_zero (p : doubleTop x d n hn) :
    originalCorrectedNormalLog x d n hn raw G p 0 = 0 := by
  change originalChartAtPositiveLinear x d n hn p (originalNormalLog x d n hn raw G p 0) = 0
  rw [originalNormalLog_zero,map_zero]

lemma originalCorrectedNormalLog_avoids (p : doubleTop x d n hn) :
    MapsTo (originalCorrectedNormalLog x d n hn raw G p) ({(0:E4)}ᶜ) ({(0:E4)}ᶜ) := by
  intro v hv hf
  apply originalNormalLog_avoids x d n hn raw G p hv
  exact (originalChartAtPositiveLinear x d n hn p).injective (hf.trans (map_zero _).symm)

def originalCorrectedNormalLogPair (p : doubleTop x d n hn) :
    SourceCapSmallConePair.ambientFourPuncturedPair ⟶ SourceCapSmallConePair.ambientFourPuncturedPair :=
  TopPair.ofSubsetMap (TopCat.ofHom (originalCorrectedNormalLog x d n hn raw G p))
    (originalCorrectedNormalLog_avoids x d n hn raw G p)

lemma originalCorrectedNormalLogPair_cohomology (p : doubleTop x d n hn) :
    TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
      (originalCorrectedNormalLogPair x d n hn raw G p) 4 = 𝟙 _ := by
  obtain ⟨L,hL,hpos⟩ := originalNormalPoint_positive_derivative x d n hn raw G p
  have hd : HasFDerivAt (originalCorrectedNormalLog x d n hn raw G p)
      (L.trans (originalChartAtPositiveLinear x d n hn p)).toContinuousLinearMap 0 :=
    (originalChartAtPositiveLinear x d n hn p).hasFDerivAt.comp 0
      (originalNormalLog_hasFDerivAt x d n hn raw G p L.toContinuousLinearMap hL)
  exact (rationalCohomologyMap_eq_derivative (originalCorrectedNormalLog x d n hn raw G p)
    (L.trans (originalChartAtPositiveLinear x d n hn p))
    (originalCorrectedNormalLog_zero x d n hn raw G p) hd
    (originalCorrectedNormalLog_avoids x d n hn raw G p) 4).trans
      (SourcePositiveLinearCohomology.positive_equiv_relativeCohomology _ hpos 4)

lemma originalNormalLog_corrected_pair (p : doubleTop x d n hn) :
    originalNormalLogPair x d n hn raw G p ≫
      (originalChartAtPositiveLinear x d n hn p).complZeroPairIso.hom =
    originalCorrectedNormalLogPair x d n hn raw G p := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro v
  rfl

theorem originalNormalFiber_class (p : doubleTop x d n hn) :
    (TopPair.singularCohomologyMap (originalNormalFiberPair x d n hn G p) 4).hom
      (originalTubeThomClass x d n hn raw) =
        AD08.normalizedClass AD08.retainedCocycle := by
  rw [originalNormalFiber_class_log,originalDoubleTangentClass_corrected_fiber]
  have h := congrArg
    (fun f => TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff) f 4)
    (originalNormalLog_corrected_pair x d n hn raw G p)
  rw [TopPair.singularCohomologyMap_comp,originalCorrectedNormalLogPair_cohomology] at h
  exact ConcreteCategory.congr_hom h (AD08.normalizedClass AD08.retainedCocycle)

#print axioms originalDoubleTangentClass_corrected_fiber
#print axioms originalCorrectedNormalLogPair_cohomology
#print axioms originalNormalFiber_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
