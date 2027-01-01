import SC25SupportNativeIntegral

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC20Actual SC22 CurrentCoefficients

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn

theorem nativeSupportTop_cocycle (O : Set (SC01.Filled x d n))
    (a : Erel x d n hn 4) (hzero : ∀ y ∈ O, a.val.val y = 0)
    (ha : dRel x d n hn 4 a = 0) :
    (((nativeSupportPair x d n hn O).chainComplex rationalCoeff).sc 4).f ≫
      nativeSupportIntegral x d n hn O 4 a.val hzero = 0 := by
  change ((nativeSupportPair x d n hn O).chainComplex rationalCoeff).d
    ((ComplexShape.down ℕ).prev 4) 4 ≫ _ = 0
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 5 4 from rfl)]
  exact nativeSupportIntegral_closed x d n hn O 4 a hzero ha

def nativeSupportEvaluation (O : Set (SC01.Filled x d n))
    (a : Erel x d n hn 4) (hzero : ∀ y ∈ O, a.val.val y = 0)
    (ha : dRel x d n hn 4 a = 0) :
    ((nativeSupportPair x d n hn O).chainComplex rationalCoeff).homology 4 ⟶ complexCoeff :=
  chainKronecker (((nativeSupportPair x d n hn O).chainComplex rationalCoeff).sc 4)
    (nativeSupportIntegral x d n hn O 4 a.val hzero)
    (nativeSupportTop_cocycle x d n hn O a hzero ha)

theorem nativeSupportEvaluation_natural (O : Set (SC01.Filled x d n))
    (hBO : GC01.actualBoundary x d n hn ⊆ O)
    (a : Erel x d n hn 4) (hzero : ∀ y ∈ O, a.val.val y = 0)
    (ha : dRel x d n hn 4 a = 0) :
    HomologicalComplex.homologyMap
      (SSetPair.chainComplexMap (smoothEnlargeMap x d n hn O hBO) rationalCoeff) 4 ≫
        nativeSupportEvaluation x d n hn O a hzero ha =
      topEvaluationOnHomology x d n hn a ha := by
  let P := AD06.relativeAdmissible x d n hn
  let Q := (nativeSupportPair x d n hn O).chainComplex rationalCoeff
  let f := SSetPair.chainComplexMap (smoothEnlargeMap x d n hn O hBO) rationalCoeff
  apply (cancel_epi (P.homologyπ 4)).mp
  rw [← Category.assoc,HomologicalComplex.homologyπ_naturality,Category.assoc]
  change HomologicalComplex.cyclesMap f 4 ≫
    (Q.sc 4).homologyπ ≫ chainKronecker (Q.sc 4) _ _ =
      (P.sc 4).homologyπ ≫ chainKronecker (P.sc 4) _ _
  rw [chainKronecker_π,chainKronecker_π]
  change HomologicalComplex.cyclesMap f 4 ≫ Q.iCycles 4 ≫ _ = P.iCycles 4 ≫ _
  rw [← Category.assoc,HomologicalComplex.cyclesMap_i,Category.assoc]
  change P.iCycles 4 ≫
    (SSetPair.chainComplexMap (smoothEnlargeMap x d n hn O hBO) rationalCoeff).f 4 ≫
      nativeSupportIntegral x d n hn O 4 a.val hzero = _
  rw [nativeSupportIntegral_from_relative]
  rfl

def nativeSupportFundamentalClass (O : Set (SC01.Filled x d n))
    (hBO : GC01.actualBoundary x d n hn ⊆ O) :
    ((nativeSupportPair x d n hn O).chainComplex rationalCoeff).homology 4 :=
  (HomologicalComplex.homologyMap
    (SSetPair.chainComplexMap (smoothEnlargeMap x d n hn O hBO) rationalCoeff) 4).hom
      (admissibleFundamentalClass x d n hn raw)

theorem nativeSupportFundamentalClass_ordinary (O : Set (SC01.Filled x d n))
    (hBO : GC01.actualBoundary x d n hn ⊆ O) :
    (HomologicalComplex.homologyMap
      (SSetPair.chainComplexMap (nativeSupportComparison x d n hn O) rationalCoeff) 4).hom
        (nativeSupportFundamentalClass x d n hn raw O hBO) =
      (HomologicalComplex.homologyMap
        (SSetPair.chainComplexMap (ordinaryEnlargeMap x d n hn O hBO) rationalCoeff) 4).hom
          (rationalFundamental x d n hn) := by
  let F := (SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
  have h := congrArg (fun f => HomologicalComplex.homologyMap (F.map f) 4)
    (enlarged_comparison_square x d n hn O hBO)
  simp only [F.map_comp,HomologicalComplex.homologyMap_comp] at h
  have hh := ConcreteCategory.congr_hom h (admissibleFundamentalClass x d n hn raw)
  change _ = (HomologicalComplex.homologyMap
    (SSetPair.chainComplexMap (ordinaryEnlargeMap x d n hn O hBO) rationalCoeff) 4).hom
      ((AD06.relativeHomologyIso x d n hn raw 4).hom.hom
        (admissibleFundamentalClass x d n hn raw)) at hh
  rw [admissibleFundamentalClass_original] at hh
  exact hh

theorem topEvaluation_on_nativeSupport (O : Set (SC01.Filled x d n))
    (hBO : GC01.actualBoundary x d n hn ⊆ O)
    (a : Erel x d n hn 4) (hzero : ∀ y ∈ O, a.val.val y = 0)
    (ha : dRel x d n hn 4 a = 0) :
    topEvaluation x d n hn raw a =
      (nativeSupportEvaluation x d n hn O a hzero ha).hom
        (nativeSupportFundamentalClass x d n hn raw O hBO) := by
  rw [topEvaluation_homology x d n hn raw a ha,
    ← nativeSupportEvaluation_natural x d n hn O hBO a hzero ha]
  rfl

theorem nativeSupportEvaluation_cycle (O : Set (SC01.Filled x d n))
    (a : Erel x d n hn 4) (hzero : ∀ y ∈ O, a.val.val y = 0)
    (ha : dRel x d n hn 4 a = 0)
    (z : ((nativeSupportPair x d n hn O).chainComplex rationalCoeff).cycles 4) :
    (nativeSupportEvaluation x d n hn O a hzero ha).hom
      ((((nativeSupportPair x d n hn O).chainComplex rationalCoeff).homologyπ 4).hom z) =
      (nativeSupportIntegral x d n hn O 4 a.val hzero).hom
        ((((nativeSupportPair x d n hn O).chainComplex rationalCoeff).iCycles 4).hom z) :=
  ConcreteCategory.congr_hom
    (chainKronecker_π (((nativeSupportPair x d n hn O).chainComplex rationalCoeff).sc 4)
      (nativeSupportIntegral x d n hn O 4 a.val hzero)
      (nativeSupportTop_cocycle x d n hn O a hzero ha)) z

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
