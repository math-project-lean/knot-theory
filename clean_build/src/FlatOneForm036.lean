import Portion036
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import CoordinateSymbol
import AddedMove
import ClosedCoreDiagonal
import PeriodExact036
import PeriodSum036
import PositiveChart036
import RationalAbs036
import TwoLog036
import MiddleSign036
import RationalReps036
import CastRead036
import RawTests036
import ThomSign036
import ChainSupport036
import ConeRegularSite036
import SurfaceMarks036
import TopAdditive036
import FinitePositive036
import CoherentSign036
import LiftIndependence036
import SmallPrism036
import PrismAffine036
import VolumeWitness036
import PairRepresentative036
import SegmentEdge036
import NativeDifferential036
import NativeStokes036

noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 335000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false

namespace Knot036.Coh
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace
open Knot036.Chart Knot036.Trivial Knot036.Forms OX07
open GG29Construction

universe v


variable {M : Type} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (B : NativeAdjointData A V)

local notation "C" => Geometry.GG37.nativeColour A V B

private def oneColour (i : A.Chart) (b : RGB) : V i →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((innerSL ℝ b).comp ((C) i).toContinuousLinearEquiv.toContinuousLinearMap)

private def oneChartMap (i : A.Chart) (b : RGB) :
    NativeOrdered A.dimension 1 (V i) →L[ℝ] (A.Model [⋀^Fin 1]→L[ℝ] ℂ) :=
  let alt := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := A.Model) (F := ℂ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  alt.comp ((ContinuousLinearMap.compL ℝ A.Model (V i) ℂ (oneColour B i b)).comp
    (Knot036.Cutoff.asLine : NativeOrdered A.dimension 1 (V i) →L[ℝ] A.Model →L[ℝ] V i))

private theorem oneChartMap_apply (i : A.Chart) (b : RGB)
    (s : NativeOrdered A.dimension 1 (V i)) (w : Fin 1 → A.Model) :
    oneChartMap B i b s w = oneColour B i b (s w) := by
  change oneColour B i b (Knot036.Cutoff.asLine s (w 0)) = _
  rw [Knot036.Cutoff.asLine_apply]
  have hw : (![w 0] : Fin 1 → A.Model) = w := by funext j; fin_cases j; rfl
  rw [hw]

variable (R1 : NativeOrderedTensorData A V (neutral B) 1)
    (s : ActualNativeCores.Source A V (neutral B) R1) (b : RGB)

def oneForm : InvariantForm A 1 := by
  refine .mk (fun i z => oneChartMap B i b (s.val i z))
    (fun i => (oneChartMap B i b).contDiff.comp_contDiffOn
      (NativeCompactCore.core_smooth s i)) ?_ ?_
  · intro i g z hz
    apply ContinuousAlternatingMap.ext
    intro w
    change oneChartMap B i b (s.val i (A.deck i g z))
        (fun j => A.deckDerivative i g z (w j)) = oneChartMap B i b (s.val i z) w
    rw [oneChartMap_apply, oneChartMap_apply, (NativeCompactCore.core_compatible s).1 i g z hz,
      R1.deck_apply i g z hz]
    simp only [ContinuousLinearEquiv.symm_apply_apply] <;> rfl
  · intro p z hz
    apply ContinuousAlternatingMap.ext
    intro w
    change oneChartMap B (A.targetChart p) b (s.val (A.targetChart p) (A.arrow p z))
        (fun j => A.derivative p z (w j)) =
      oneChartMap B (A.sourceChart p) b (s.val (A.sourceChart p) z) w
    rw [oneChartMap_apply, oneChartMap_apply, (NativeCompactCore.core_compatible s).2 p z hz,
      R1.overlap_apply p z hz]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    change ((inner ℝ b ((C) (A.targetChart p)
        (transfer B (A.sourceChart p) (A.targetChart p) (s.val (A.sourceChart p) z w)))) : ℂ) =
      ((inner ℝ b ((C) (A.sourceChart p) (s.val (A.sourceChart p) z w))) : ℂ)
    rw [colour_read]

theorem oneForm_apply (i : A.Chart) (z : A.Model) (v : Fin 1 → A.Model) :
    (oneForm B R1 s b).coefficient i z v = ((inner ℝ b ((C) i (s.val i z v))) : ℂ) :=
  oneChartMap_apply B i b (s.val i z) v

theorem oneForm_deriv (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) (u v : A.Model) :
    (derivForm (oneForm B R1 s b)).coefficient i z ![u, v] =
      ((inner ℝ b ((C) i (fderiv ℝ (s.val i) z u ![v] - fderiv ℝ (s.val i) z v ![u]))) : ℂ) := by
  let α := (oneForm B R1 s b).coefficient i
  have hs : DifferentiableAt ℝ (s.val i) z :=
    ((NativeCompactCore.core_smooth s i).contDiffAt
      ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp)
  have hF : fderiv ℝ α z = (oneChartMap B i b).comp (fderiv ℝ (s.val i) z) :=
    ((oneChartMap B i b).hasFDerivAt.comp z hs.hasFDerivAt).fderiv
  have hSlot (w : A.Model) (q : Fin 1 → A.Model) :
      SC03.coeffDerivative 1 α (A.domain i) z w q =
        oneColour B i b (fderiv ℝ (s.val i) z w q) := by
    let ev := ContinuousAlternatingMap.apply ℝ A.Model ℂ q
    have ha : DifferentiableAt ℝ α z :=
      (oneChartMap B i b).differentiableAt.comp z hs
    change fderivWithin ℝ (ev ∘ α) (A.domain i) z w = _
    rw [fderivWithin_of_isOpen (A.domain_open i) hz, (ev.hasFDerivAt.comp z ha.hasFDerivAt).fderiv,
      hF, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact oneChartMap_apply B i b _ q
  have ha : DifferentiableWithinAt ℝ α (A.domain i) z :=
    ((oneForm B R1 s b).smooth i).differentiableOn (by simp) z hz
  have he := SC03.extDerivWithin_apply_one_native α (A.domain i) z ha
    ((A.domain_open i).uniqueDiffOn z hz) ![u, v]
  rw [hSlot, hSlot] at he
  change extDerivWithin α (A.domain i) z ![u, v] =
    oneColour B i b (fderiv ℝ (s.val i) z u ![v]) -
      oneColour B i b (fderiv ℝ (s.val i) z v ![u]) at he
  rw [← deriv_read (oneForm B R1 s b) i z hz]
  exact he.trans (map_sub (oneColour B i b) _ _).symm

#print axioms oneForm
#print axioms oneForm_apply
#print axioms oneForm_deriv

end Knot036.Coh

end
