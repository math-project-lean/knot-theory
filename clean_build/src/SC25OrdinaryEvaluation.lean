import SC25TopEvaluation

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC20Actual CurrentCoefficients

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn

theorem ordinaryTopIntegration_cocycle (a : Erel x d n hn 4)
    (ha : dRel x d n hn 4 a = 0) :
    ((AD06.relativeOrdinary x d n hn).sc 4).f ≫
      P029Ordinary.relativeRepresentative x d n hn raw 4 a = 0 := by
  change (AD06.relativeOrdinary x d n hn).d ((ComplexShape.down ℕ).prev 4) 4 ≫ _ = 0
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 5 4 from rfl)]
  exact P029Ordinary.relativeRepresentative_closed x d n hn raw 4 a ha

/-- Kronecker pairing with the very same ordinary DR representative used
by the final P029 de Rham isomorphism. -/
def ordinaryTopEvaluationOnHomology (a : Erel x d n hn 4)
    (ha : dRel x d n hn 4 a = 0) :
    (AD06.relativeOrdinary x d n hn).homology 4 ⟶ complexCoeff :=
  chainKronecker ((AD06.relativeOrdinary x d n hn).sc 4)
    (P029Ordinary.relativeRepresentative x d n hn raw 4 a)
    (ordinaryTopIntegration_cocycle x d n hn raw a ha)

/-- The actual cone homotopy is a coboundary, hence vanishes on cycles.
This identifies SC22 evaluation with the P029 ordinary representative. -/
theorem topEvaluationOnHomology_ordinary (a : Erel x d n hn 4)
    (ha : dRel x d n hn 4 a = 0) :
    topEvaluationOnHomology x d n hn a ha =
      HomologicalComplex.homologyMap (AD06.relativeMap x d n hn) 4 ≫
        ordinaryTopEvaluationOnHomology x d n hn raw a ha := by
  let K := AD06.relativeAdmissible x d n hn
  let L := AD06.relativeOrdinary x d n hn
  let f := AD06.relativeMap x d n hn
  let A := P029Global.relativeIntegralLinear x d n hn 4 a
  let B := P029Ordinary.relativeRepresentative x d n hn raw 4 a
  apply (cancel_epi (K.homologyπ 4)).mp
  change (K.sc 4).homologyπ ≫ chainKronecker (K.sc 4) A _ =
    K.homologyπ 4 ≫ HomologicalComplex.homologyMap f 4 ≫
      chainKronecker (L.sc 4) B _
  rw [chainKronecker_π, ←Category.assoc, HomologicalComplex.homologyπ_naturality,
    Category.assoc]
  change K.iCycles 4 ≫ A = HomologicalComplex.cyclesMap f 4 ≫
    (L.sc 4).homologyπ ≫ chainKronecker (L.sc 4) B _
  rw [chainKronecker_π]
  change K.iCycles 4 ≫ A = HomologicalComplex.cyclesMap f 4 ≫ L.iCycles 4 ≫ B
  rw [←Category.assoc, HomologicalComplex.cyclesMap_i, Category.assoc]
  have hdiff := P022DR04.relative_inverse_coboundary x d n hn raw complexCoeff 3 A
    (P029Ordinary.relativeIntegral_closed x d n hn 4 a ha)
  change A - f.f 4 ≫ B = K.d 4 3 ≫ _ at hdiff
  have hz : K.iCycles 4 ≫ (A - f.f 4 ≫ B) = 0 := by
    rw [hdiff, ←Category.assoc, K.iCycles_d 4 3, zero_comp]
  rw [comp_sub] at hz
  exact sub_eq_zero.mp hz

/-- The result is evaluated on PD11's original relative fundamental class,
not a separately selected class or a rescaled one. -/
theorem topEvaluation_ordinary (a : Erel x d n hn 4)
    (ha : dRel x d n hn 4 a = 0) :
    topEvaluation x d n hn raw a =
      (ordinaryTopEvaluationOnHomology x d n hn raw a ha).hom
        (PD11.originalRelativeFundamentalClass x d n hn) := by
  rw [topEvaluation_homology x d n hn raw a ha,
    topEvaluationOnHomology_ordinary x d n hn raw a ha]
  change (ordinaryTopEvaluationOnHomology x d n hn raw a ha).hom
    ((AD06.relativeHomologyIso x d n hn raw 4).hom.hom
      (admissibleFundamentalClass x d n hn raw)) = _
  rw [admissibleFundamentalClass_original]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
