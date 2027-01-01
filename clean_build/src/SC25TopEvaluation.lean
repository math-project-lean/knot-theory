import SC25Fundamental
import P029OrdinaryMaps

universe uRaw36

/-! Literal SC22 evaluation on the original fundamental class transported
through the already proved AD06 inclusion isomorphism. Representative choices
are confined to the same homology class and are removed on closed inputs. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC20Actual CurrentCoefficients

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn

/-- The original class transported through the fixed inclusion, not a new
fundamental-class construction or a new normalization. -/
def admissibleFundamentalClass : (AD06.relativeAdmissible x d n hn).homology 4 :=
  (AD06.relativeHomologyIso x d n hn raw 4).inv.hom (rationalFundamental x d n hn)

theorem admissibleFundamentalClass_original :
    (AD06.relativeHomologyIso x d n hn raw 4).hom.hom
      (admissibleFundamentalClass x d n hn raw) = rationalFundamental x d n hn := by
  exact (AD06.relativeHomologyIso x d n hn raw 4).inv_hom_id_apply _

/-- The existing PD12 splitting chooses a representative of this class only. -/
def admissibleFundamentalCycle : (AD06.relativeAdmissible x d n hn).cycles 4 :=
  (PD12.rationalDegreeSplit (AD06.relativeAdmissible x d n hn) 4).homologySection
    (admissibleFundamentalClass x d n hn raw)

theorem admissibleFundamentalCycle_class :
    ((AD06.relativeAdmissible x d n hn).homologyπ 4).hom
      (admissibleFundamentalCycle x d n hn raw) = admissibleFundamentalClass x d n hn raw :=
  LinearMap.congr_fun
    (PD12.rationalDegreeSplit (AD06.relativeAdmissible x d n hn) 4).homology_right
    (admissibleFundamentalClass x d n hn raw)

def admissibleFundamentalChain : (AD06.relativeAdmissible x d n hn).X 4 :=
  ((AD06.relativeAdmissible x d n hn).iCycles 4).hom
    (admissibleFundamentalCycle x d n hn raw)

theorem admissibleFundamentalChain_closed :
    ((AD06.relativeAdmissible x d n hn).d 4 3).hom
      (admissibleFundamentalChain x d n hn raw) = 0 :=
  ConcreteCategory.congr_hom ((AD06.relativeAdmissible x d n hn).iCycles_d 4 3)
    (admissibleFundamentalCycle x d n hn raw)

/-- Complex linear evaluation of the literal integration cochain on the
transported original fundamental cycle. -/
def topEvaluation : Erel x d n hn 4 →ₗ[ℂ] ℂ where
  toFun a := (P029Global.relativeIntegralLinear x d n hn 4 a).hom
    (admissibleFundamentalChain x d n hn raw)
  map_add' a b := by
    rw [map_add]
    rfl
  map_smul' c a := by
    rw [map_smul]
    rfl

theorem topEvaluation_SC22 (a : Erel x d n hn 4) :
    topEvaluation x d n hn raw a =
      (SC22.relativeIntegration x d n hn 4 a).hom
        (admissibleFundamentalChain x d n hn raw) := rfl

theorem topIntegration_cocycle (a : Erel x d n hn 4)
    (ha : dRel x d n hn 4 a = 0) :
    ((AD06.relativeAdmissible x d n hn).sc 4).f ≫
      P029Global.relativeIntegralLinear x d n hn 4 a = 0 := by
  change (AD06.relativeAdmissible x d n hn).d ((ComplexShape.down ℕ).prev 4) 4 ≫ _ = 0
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 5 4 from rfl)]
  exact P029Ordinary.relativeIntegral_closed x d n hn 4 a ha

/-- Actual Kronecker descent for a closed relative top form. -/
def topEvaluationOnHomology (a : Erel x d n hn 4)
    (ha : dRel x d n hn 4 a = 0) :
    (AD06.relativeAdmissible x d n hn).homology 4 ⟶ complexCoeff :=
  chainKronecker ((AD06.relativeAdmissible x d n hn).sc 4)
    (P029Global.relativeIntegralLinear x d n hn 4 a)
    (topIntegration_cocycle x d n hn a ha)

theorem topEvaluationOnHomology_cycle (a : Erel x d n hn 4)
    (ha : dRel x d n hn 4 a = 0)
    (z : (AD06.relativeAdmissible x d n hn).cycles 4) :
    (topEvaluationOnHomology x d n hn a ha).hom
      (((AD06.relativeAdmissible x d n hn).homologyπ 4).hom z) =
      (SC22.relativeIntegration x d n hn 4 a).hom
        (((AD06.relativeAdmissible x d n hn).iCycles 4).hom z) :=
  ConcreteCategory.congr_hom
    (chainKronecker_π ((AD06.relativeAdmissible x d n hn).sc 4)
      (P029Global.relativeIntegralLinear x d n hn 4 a)
      (topIntegration_cocycle x d n hn a ha)) z

theorem topEvaluation_homology (a : Erel x d n hn 4)
    (ha : dRel x d n hn 4 a = 0) :
    topEvaluation x d n hn raw a =
      (topEvaluationOnHomology x d n hn a ha).hom
        (admissibleFundamentalClass x d n hn raw) := by
  rw [← admissibleFundamentalCycle_class x d n hn raw,
    topEvaluationOnHomology_cycle]
  rfl

/-- Any representative of the same transported original class gives the
same evaluation. The hypotheses concern representatives, not the result. -/
theorem topEvaluation_representative (a : Erel x d n hn 4)
    (ha : dRel x d n hn 4 a = 0)
    (z : (AD06.relativeAdmissible x d n hn).cycles 4)
    (hz : ((AD06.relativeAdmissible x d n hn).homologyπ 4).hom z =
      admissibleFundamentalClass x d n hn raw) :
    topEvaluation x d n hn raw a =
      (SC22.relativeIntegration x d n hn 4 a).hom
        (((AD06.relativeAdmissible x d n hn).iCycles 4).hom z) := by
  rw [topEvaluation_homology x d n hn raw a ha, ← hz,
    topEvaluationOnHomology_cycle]

theorem topEvaluation_boundary_change (a : Erel x d n hn 4)
    (ha : dRel x d n hn 4 a = 0)
    (b : (AD06.relativeAdmissible x d n hn).X 5) :
    (SC22.relativeIntegration x d n hn 4 a).hom
      (admissibleFundamentalChain x d n hn raw +
        ((AD06.relativeAdmissible x d n hn).d 5 4).hom b) =
      topEvaluation x d n hn raw a := by
  rw [map_add, SC22.relativeIntegration_boundary_evaluation x d n hn 4 a ha b, add_zero]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
