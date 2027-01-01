import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ProducedGlobalCalibratedCapAtlas
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualFirstCopyCanonicalOrientation
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Filter Topology
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel


def ActualDoubleCertificate (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (A : ChartedSpace ((Fin 3 → ℝ) × ℝ) (ActualAuxiliaryDouble x d n hn)) : Prop :=
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    let B := actualBoundary x d n hn
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
    ∃ H : ↥(B ×ˢ Set.Ico 0 ε) ≃ₜ ↥(range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)),
    (∀ z, (H z).val = γ z.val) ∧
    ContMDiffOn (I.prod (modelWithCornersSelf ℝ ℝ)) I ∞ γ (B ×ˢ Set.Ico 0 ε) ∧
    ContMDiffOn I (I.prod (modelWithCornersSelf ℝ ℝ)) ∞ (collarInverseMap B ε γ H)
      (range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)) ∧
    ∃ hU : IsOpen (range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)),
    let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
    let e := collarProductHomeomorph B ε γ H
    ∃ he : ∀ a, e a ∈ subsetBoundary B U ↔ a ∈ boundedHalfBoundary B ε,
    let c := fun p : B => collarDoubleEuclideanSeam B U ε hU e he p (actualBoundaryPartialChart x d n hn p);
      (letI := A; IsManifold (modelWithCornersSelf ℝ ((Fin 3 → ℝ) × ℝ)) ∞ (ActualAuxiliaryDouble x d n hn)) ∧
      A.atlas = doubleAtlasFromSeam x d n hn c ∧
      CompactSpace (ActualAuxiliaryDouble x d n hn) ∧ T2Space (ActualAuxiliaryDouble x d n hn) ∧
      ProducedGeneratorOrientationLaws x d n hn (actualDoubleGeneratorChart x d n hn U ε hU e he) A ∧
      (∀ (p b : B) (side : Bool) (t : ℝ), t ∈ Set.Ico 0 ε →
        (inclusion B side (γ (b.val,t)) ∈ (c p).source ↔ b ∈ (actualBoundaryPartialChart x d n hn p).source) ∧
        c p (inclusion B side (γ (b.val,t))) = (actualBoundaryPartialChart x d n hn p b,signedNormal side t)) ∧
      (∀ (p : B) (side : Bool) (u : (Fin 3 → ℝ) × ℝ), u ∈ (c p).target →
        (c p).symm u ∈ range (inclusion B side) → u.1 ∈ (actualBoundaryPartialChart x d n hn p).target ∧
        signedNormal side u.2 ∈ Set.Ico 0 ε ∧ (c p).symm u = inclusion B side
          (γ (((actualBoundaryPartialChart x d n hn p).symm u.1).val, signedNormal side u.2))) ∧
      (∀ (p : CapFilledCarrier x d n) (u : EuclideanSpace ℝ (Fin 4)),
        u ∈ (extChartAt I p).target ∩ {z : EuclideanSpace ℝ (Fin 4) | 0 < z.ofLp 0} →
        0 < actualDoubleInteriorCanonicalCalibration x d n true p (originalFirstCopyCoordinateMap x d n hn p u) *
          (fderiv ℝ (originalFirstCopyCoordinateMap x d n hn p) u).toLinearMap.det *
          actualFilledCoordinateCalibration x d n p (I.symm u)) ∧
      (∀ p : B, c p ∈ A.atlas ∧ ∀ side : Bool, inclusion B side p.val ∈ (c p).source) ∧
      (∀ p : B, γ (p.val,0) = p.val) ∧
      ∀ p : B, ∃ C : CalibratedLocalBoundaryFlowChart B γ p.val
                      (actualFilledPointCalibration x d n hn p.val),
      let bc := actualBoundaryPartialChart x d n hn p
      let E := extChartAt I p.val
      ∀ side : Bool, ∀ z : EuclideanSpace ℝ (Fin 4), tangentialProjectCLM4 z ∈ bc.target →
        (bc.symm (tangentialProjectCLM4 z)).val ∈ C.domain →
        z.ofLp 0 ∈ Set.Ico 0 (min C.time ε) →
        let transition := (fun w => tangentNormalSplit4.symm (c p (inclusion B side (E.symm w))))
        (transition =ᶠ[𝓝[positiveHalf4] (C.chart z)]
          (fun w => tangentNormalSplit4.symm (actualSeamSideLinear side (tangentNormalSplit4 (C.chart.symm w))))) ∧
        0 < (if side then (1 : ℝ) else -1) * (fderivWithin ℝ transition (C.chart.target ∩ positiveHalf4) (C.chart z)).toLinearMap.det ∧
        (side = true →
          let y := C.chart z
          let T := actualSeamCoordinateCalibration x d n hn p (c p (inclusion B true (E.symm y)))
          let V := actualFilledCoordinateCalibration x d n p.val (I.symm y)
          T = V ∧ 0 < T * (fderivWithin ℝ transition (C.chart.target ∩ positiveHalf4) y).toLinearMap.det * V)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel
/-- The fixed GC01 output for the literal auxiliary cap double, not the physical X:
the specified atlas, together with a single original-collar proof of every law. -/
def GC01Data (x : TargetSpectralPoint) (d : SourceEndpointContracts.SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) :=
  { A : ChartedSpace ((Fin 3 → ℝ) × ℝ) (GC01.ActualAuxiliaryDouble x d n hn) // GC01.ActualDoubleCertificate x d n hn A }

namespace GC01Data
variable {x : TargetSpectralPoint} {d : SourceEndpointContracts.SourceWorkingDisk x} {n : ℕ} {hn : 0 < n}
def atlas (W : GC01Data x d n hn) : ChartedSpace ((Fin 3 → ℝ) × ℝ) (GC01.ActualAuxiliaryDouble x d n hn) := W.val
theorem certificate (W : GC01Data x d n hn) : GC01.ActualDoubleCertificate x d n hn W.atlas := W.property
def firstCopy (_W : GC01Data x d n hn) :
    C(CapFilledCarrier x d n, GC01.ActualAuxiliaryDouble x d n hn) :=
  ⟨GC01.inclusion (GC01.actualBoundary x d n hn) true,GC01.inclusion_continuous _ _⟩
@[simp] theorem firstCopy_apply (W : GC01Data x d n hn) (z : CapFilledCarrier x d n) :
    W.firstCopy z = GC01.inclusion (GC01.actualBoundary x d n hn) true z := rfl
end GC01Data
#print axioms GC01Data.firstCopy_apply
end KnotHolonomy.ContractRevision20261117.SourceForward0306
