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
set_option Elab.async false
set_option debug.skipKernelTC false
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

variable {M : Type} [TopologicalSpace M] [hT2 : T2Space M]
    {A : NativeAtlasData M} {V : A.Chart → Type v}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (B : NativeAdjointData A V)
    (R2 : NativeAlternatingTensorData A V (neutral B) 2)

local notation "C" => Geometry.GG37.nativeColour A V B
local notation "Core₂" => NativeCompactCore.Core A (fun i => NativeAlternating A.dimension 2 (V i))
    R2.toNativeLinearTransport
local notation "AltR" => (A.Model [⋀^Fin 2]→L[ℝ] ℝ)
local notation "AltC" => (A.Model [⋀^Fin 2]→L[ℝ] ℂ)

private def complexify : AltR →L[ℝ] AltC :=
  ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ A.Model ℝ ℂ (Fin 2) Complex.ofRealCLM

private def twoReal (s : Core₂) (b : RGB) (i : A.Chart) (z : A.Model) : AltR :=
  let L := (innerSL ℝ b).comp ((C) i).toContinuousLinearEquiv.toContinuousLinearMap
  ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ A.Model (V i) ℝ (Fin 2) L (s.val i z)

private theorem twoReal_smooth (s : Core₂) (b : RGB) (i : A.Chart) :
    ContDiffOn ℝ ∞ (twoReal B R2 s b i) (A.domain i) := by
  let L := (innerSL ℝ b).comp ((C) i).toContinuousLinearEquiv.toContinuousLinearMap
  let J := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ A.Model (V i) ℝ (Fin 2) L
  exact J.contDiff.comp_contDiffOn (NativeCompactCore.core_smooth s i)

include hT2

def twoForm (s : Core₂) (b : RGB) : InvariantForm A 2 := by
  let f (i : A.Chart) (z : A.Model) := complexify (A:=A) (twoReal B R2 s b i z)
  have h := NativeCompactCore.core_compatible s
  refine .mk f (fun i => (complexify (A:=A)).contDiff.comp_contDiffOn
    (twoReal_smooth B R2 s b i)) ?_ ?_
  · intro i k z hz
    apply ContinuousAlternatingMap.ext
    intro w
    change (↑(inner ℝ b ((C) i
      (s.val i (A.deck i k z) (fun j => A.deckDerivative i k z (w j))))) : ℂ) =
      (↑(inner ℝ b ((C) i (s.val i z w))) : ℂ)
    rw [h.1 i k z hz, R2.deck_apply i k z hz]
    simp only [neutral, ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.symm_apply_apply]
  · intro a z hz
    apply ContinuousAlternatingMap.ext
    intro w
    change (↑(inner ℝ b ((C) (A.targetChart a)
      (s.val (A.targetChart a) (A.arrow a z) (fun j => A.derivative a z (w j))))) : ℂ) =
      (↑(inner ℝ b ((C) (A.sourceChart a) (s.val (A.sourceChart a) z w))) : ℂ)
    rw [h.2 a z hz, R2.overlap_apply a z hz]
    simp only [neutral, colour_read, ContinuousLinearEquiv.symm_apply_apply]

theorem twoForm_apply (s : Core₂) (b : RGB) (i : A.Chart) (z : A.Model)
    (w : Fin 2 → A.Model) :
    (twoForm B R2 s b).coefficient i z w = (↑(inner ℝ b ((C) i (s.val i z w))) : ℂ) :=
  rfl

theorem twoForm_real (s : Core₂) (b : RGB) : OX07.IsReal A (twoForm B R2 s b) := by
  intro i z _ w
  rw [twoForm_apply, Complex.ofReal_im]

theorem twoForm_deriv_real (s : Core₂) (b : RGB) (i : A.Chart) (z : A.Model)
    (hz : z ∈ A.domain i) (w : Fin 3 → A.Model) :
    ((derivForm (twoForm B R2 s b)).coefficient i z w).im = 0 := by
  let L := complexify (A:=A)
  let a := twoReal B R2 s b i
  have ha : DifferentiableAt ℝ a z :=
    ((twoReal_smooth B R2 s b i).contDiffAt ((A.domain_open i).mem_nhds hz)).differentiableAt
      (by simp)
  have hD : fderiv ℝ (fun y => L (a y)) z = L.comp (fderiv ℝ a z) :=
    (L.hasFDerivAt.comp z ha.hasFDerivAt).fderiv
  change Complex.imCLM (ContinuousAlternatingMap.alternatizeUncurryFin
    (fderiv ℝ (fun y => L (a y)) z) w) = 0
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, hD, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_zsmul]
  change ((-1 : ℤ) ^ (j : ℕ)) •
    (↑(fderiv ℝ a z (w j) (Fin.removeNth j w)) : ℂ).im = 0
  simp only [Complex.ofReal_im, smul_zero]

#print axioms twoForm
#print axioms twoForm_apply
#print axioms twoForm_real
#print axioms twoForm_deriv_real

end Knot036.Coh
end
