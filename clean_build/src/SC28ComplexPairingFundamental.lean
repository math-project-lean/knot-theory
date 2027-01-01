import SC28ComplexPairingOriginalCup
import SC28ComplexPairingCupTransport
import SC25TopEvaluation

universe uRaw36

/-! Evaluation on the very same original rational fundamental class after
the actual AD06 inclusion of admissible chains. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
open SC20Actual SC22 SC24 DG01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

theorem closedEvaluation_homologous (K : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    (A : K.X 4 ⟶ complexCoeff) (ha : K.d 5 4 ≫ A = 0)
    (z w : K.cycles 4) (hzw : (K.homologyπ 4).hom z = (K.homologyπ 4).hom w) :
    A.hom ((K.iCycles 4).hom z) = A.hom ((K.iCycles 4).hom w) := by
  obtain ⟨b, hb⟩ := (K.moduleCat_homologyπ_eq_iff (n := 4) (m := 5) (by simp) z w).mp hzw
  have h := congrArg A.hom hb
  have hd := ConcreteCategory.congr_hom ha b
  change A.hom ((K.d 5 4).hom b) = 0 at hd
  rw [map_sub] at h
  exact sub_eq_zero.mp (h.symm.trans hd)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

theorem originalFundamental_admissible_class :
    ((AD06.relativeOrdinary x d n hn).homologyπ 4).hom
      (PD12.originalPhysicalRationalCycle x d n hn) =
    ((AD06.relativeOrdinary x d n hn).homologyπ 4).hom
      ((HomologicalComplex.cyclesMap (AD06.relativeMap x d n hn) 4).hom
        (SC25.admissibleFundamentalCycle x d n hn raw)) := by
  have hp : ((AD06.relativeOrdinary x d n hn).homologyπ 4).hom
      (PD12.originalPhysicalRationalCycle x d n hn) =
      PD11.originalRelativeFundamentalClass x d n hn :=
    PD12.originalPhysicalRationalCycle_class x d n hn
  rw [hp]
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (AD06.relativeMap x d n hn) 4)
    (SC25.admissibleFundamentalCycle x d n hn raw)
  change (HomologicalComplex.homologyMap (AD06.relativeMap x d n hn) 4).hom
    (((AD06.relativeAdmissible x d n hn).homologyπ 4).hom
      (SC25.admissibleFundamentalCycle x d n hn raw)) = _ at h
  rw [SC25.admissibleFundamentalCycle_class] at h
  exact (SC25.admissibleFundamentalClass_original x d n hn raw).symm.trans h

theorem originalFundamental_admissible_evaluation
    (A : (AD06.relativeOrdinary x d n hn).X 4 ⟶ complexCoeff)
    (ha : (AD06.relativeOrdinary x d n hn).d 5 4 ≫ A = 0) :
    A.hom (PD12.originalPhysicalCycle x d n hn) =
      A.hom (((AD06.relativeMap x d n hn).f 4).hom
        (SC25.admissibleFundamentalChain x d n hn raw)) := by
  have h := closedEvaluation_homologous (AD06.relativeOrdinary x d n hn) A ha
    (PD12.originalPhysicalRationalCycle x d n hn)
    ((HomologicalComplex.cyclesMap (AD06.relativeMap x d n hn) 4).hom
      (SC25.admissibleFundamentalCycle x d n hn raw))
    (originalFundamental_admissible_class x d n hn raw)
  have hp : ((AD06.relativeOrdinary x d n hn).iCycles 4).hom
      (PD12.originalPhysicalRationalCycle x d n hn) = PD12.originalPhysicalCycle x d n hn :=
    PD12.originalPhysicalRationalCycle_i x d n hn
  rw [hp] at h
  have hi := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (AD06.relativeMap x d n hn) 4)
    (SC25.admissibleFundamentalCycle x d n hn raw)
  change ((AD06.relativeOrdinary x d n hn).iCycles 4).hom
    ((HomologicalComplex.cyclesMap (AD06.relativeMap x d n hn) 4).hom
      (SC25.admissibleFundamentalCycle x d n hn raw)) =
    ((AD06.relativeMap x d n hn).f 4).hom
      (SC25.admissibleFundamentalChain x d n hn raw) at hi
  exact h.trans (congrArg A.hom hi)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
