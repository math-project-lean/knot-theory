import SC25SupportCube

universe uRaw36

/-! Reflection of the original ordinary fundamental class through the
proved admissible-to-ordinary support comparison. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC20Actual SC22 CurrentCoefficients P013Local

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

/-- The equality is reflected by the actual homology isomorphism; no
choice of a second fundamental class is made. -/
theorem nativeSupportFundamentalClass_eq_cycle (O : Set (SC01.Filled x d n))
    (hBO : GC01.actualBoundary x d n hn ⊆ O)
    [QuasiIso (SSetPair.chainComplexMap (nativeSupportComparison x d n hn O) rationalCoeff)]
    (z : ((nativeSupportPair x d n hn O).chainComplex rationalCoeff).cycles 4)
    (hz : (HomologicalComplex.homologyMap
      (SSetPair.chainComplexMap (nativeSupportComparison x d n hn O) rationalCoeff) 4).hom
        ((((nativeSupportPair x d n hn O).chainComplex rationalCoeff).homologyπ 4).hom z) =
      (HomologicalComplex.homologyMap
        (SSetPair.chainComplexMap (ordinaryEnlargeMap x d n hn O hBO) rationalCoeff) 4).hom
          (rationalFundamental x d n hn)) :
    nativeSupportFundamentalClass x d n hn raw O hBO =
      (((nativeSupportPair x d n hn O).chainComplex rationalCoeff).homologyπ 4).hom z := by
  apply (ModuleCat.mono_iff_injective (HomologicalComplex.homologyMap
    (SSetPair.chainComplexMap (nativeSupportComparison x d n hn O) rationalCoeff) 4)).mp
      inferInstance
  exact (nativeSupportFundamentalClass_ordinary x d n hn raw O hBO).trans hz.symm

/-- Evaluation on the SAME original fundamental class may therefore be
computed on this literal supported admissible cycle. -/
theorem topEvaluation_on_support_cycle (O : Set (SC01.Filled x d n))
    (hBO : GC01.actualBoundary x d n hn ⊆ O)
    [QuasiIso (SSetPair.chainComplexMap (nativeSupportComparison x d n hn O) rationalCoeff)]
    (a : Erel x d n hn 4) (hzero : ∀ y ∈ O, a.val.val y = 0)
    (ha : dRel x d n hn 4 a = 0)
    (z : ((nativeSupportPair x d n hn O).chainComplex rationalCoeff).cycles 4)
    (hz : (HomologicalComplex.homologyMap
      (SSetPair.chainComplexMap (nativeSupportComparison x d n hn O) rationalCoeff) 4).hom
        ((((nativeSupportPair x d n hn O).chainComplex rationalCoeff).homologyπ 4).hom z) =
      (HomologicalComplex.homologyMap
        (SSetPair.chainComplexMap (ordinaryEnlargeMap x d n hn O hBO) rationalCoeff) 4).hom
          (rationalFundamental x d n hn)) :
    topEvaluation x d n hn raw a =
      (nativeSupportIntegral x d n hn O 4 a.val hzero).hom
        ((((nativeSupportPair x d n hn O).chainComplex rationalCoeff).iCycles 4).hom z) := by
  rw [topEvaluation_on_nativeSupport x d n hn raw O hBO a hzero ha,
    nativeSupportFundamentalClass_eq_cycle x d n hn raw O hBO z hz]
  exact nativeSupportEvaluation_cycle x d n hn O a hzero ha z

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
