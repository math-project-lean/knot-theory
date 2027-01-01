import MakeScalar036
import GradientAlternation036
import ScalarGradient036
import K036IncomingMassChart
import CylinderTargetInverse
import RightBackEnergy
import RetainedClosedOutside
import CapClosedSquare
import TangentEvaluation036
import PureTerms036
import NativeCube036
import OpenComparison036
import ColourPrimitive036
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

universe u v

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {A : NativeAtlasData M}
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (B : NativeAdjointData A V) (R0 : NativeOrderedTensorData A V (neutral B) 0)
    (R1 : NativeOrderedTensorData A V (neutral B) 1) (L : NativeAtlasLaws A)

local notation "C" => Geometry.GG37.nativeColour A V B
local notation "Gr" => scalarGradient B R0 R1 L
local notation "Scal" => ActualNativeCores.Scalar A V (neutral B) R0
local notation "One" => ActualNativeCores.Source A V (neutral B) R1

theorem gradient_at (f : Scal) (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) (u : A.Model) :
    fderiv ℝ (nativeValue B R0 f i) z u = (C) i (((Gr) f).val i z ![u]) :=
  gradient_colour B R0 R1 f ((Gr) f) (scalarGradient_read B R0 R1 L f) i z hz u

theorem exact_one (s : One) (I : OX04Input A) (D : OX04DRInput A I)
    (h1 : Subsingleton (Knot036.Pairing.HC (ordinarySSet (M:=M)) 1))
    (hc : ∀ b : RGB, OX07.Closed A (oneForm B R1 s b)) :
    ∃ f : Scal, (Gr) f = s := by
  obtain ⟨φ,hφ,hd⟩ := colour_primitive B R1 s I D h1 hc
  let f := makeScalar B R0 L φ hφ
  refine ⟨f,NativeCompactCore.ext_on ?_⟩
  intro i z hz
  have he : nativeValue B R0 f i =ᶠ[𝓝 z] φ ∘ A.projection i := by
    filter_upwards [(A.domain_open i).mem_nhds hz] with y hy
    exact nativeValue_make B R0 L φ hφ i y hy
  apply ContinuousMultilinearMap.ext
  intro p
  rw [show p = ![p 0] from funext fun j => by fin_cases j; rfl]
  apply ((C) i).injective
  rw [← gradient_at B R0 R1 L f i z hz,he.fderiv_eq, hd i z hz]

theorem scalar_flat (hM : PreconnectedSpace M) (f : Scal) (h : (Gr) f = 0) :
    ∃ c, fixedScalar B R0 L c = f := by
  have hd (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
      fderiv ℝ (nativeValue B R0 f i) z = 0 := by
    ext u
    rw [gradient_at B R0 R1 L f i z hz, h]
    simp
  obtain ⟨c,hc⟩ := scalar_descent B R0 f L hM hd
  refine ⟨c, NativeCompactCore.ext_on ?_⟩
  intro i z hz
  apply ContinuousMultilinearMap.ext
  intro p
  rw [show p = Fin.elim0 from Subsingleton.elim _ _]
  exact ((C) i).injective ((nativeValue_fixed B R0 L c i z hz).trans (hc i z hz).symm)

theorem fixed_gradient (c : RGB) : (Gr) (fixedScalar B R0 L c) = 0 := by
  apply NativeCompactCore.ext_on
  intro i z hz
  have he : nativeValue B R0 (fixedScalar B R0 L c) i =ᶠ[𝓝 z] fun _ => c := by
    filter_upwards [(A.domain_open i).mem_nhds hz] with y hy
    exact nativeValue_fixed B R0 L c i y hy
  apply ContinuousMultilinearMap.ext
  intro p
  rw [show p = ![p 0] from funext fun j => by fin_cases j; rfl]
  apply ((C) i).injective
  rw [← gradient_at B R0 R1 L _ i z hz,he.fderiv_eq]
  simp

theorem fixed_injective (hM : Nonempty M) : Injective (fixedScalar B R0 L) := by
  intro c d h
  obtain ⟨m⟩ := hM
  obtain ⟨i,z,hz,_⟩ := A.covers m
  rw [← nativeValue_fixed B R0 L c i z hz,h,nativeValue_fixed]
  exact hz

#print axioms gradient_at
#print axioms exact_one
#print axioms scalar_flat
#print axioms fixed_gradient
#print axioms fixed_injective
end Knot036.Coh
end
