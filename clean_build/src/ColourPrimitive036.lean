import FlatOneForm036
import PatchIndex036
import TopTest036
import NativeHomotopy036
import GridTests036
import TraceTerms036
import JoinedCells036
import SmoothPrimitive036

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

variable {M : Type} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (B : NativeAdjointData A V)
    (R1 : NativeOrderedTensorData A V (neutral B) 1)
    (s : ActualNativeCores.Source A V (neutral B) R1)

theorem colour_primitive (I : OX04Input A) (D : OX04DRInput A I)
    (h1 : Subsingleton (Knot036.Pairing.HC (ordinarySSet (M:=M)) 1))
    (hc : ∀ b : RGB, OX07.Closed A (oneForm B R1 s b)) :
    ∃ φ : M → RGB, (∀ i, ContDiffOn ℝ ∞ (φ ∘ A.projection i) (A.domain i)) ∧
      ∀ i z, z ∈ A.domain i → ∀ v,
        fderiv ℝ (φ ∘ A.projection i) z v =
          Geometry.GG37.nativeColour A V B i (s.val i z ![v]) := by
  classical
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hPrimitive (k : Fin 3) :=
    Knot036.Pairing.real_primitive I D h1 (oneForm B R1 s (e k)) (hc (e k))
  choose f hf hF using hPrimitive
  let φ (p : M) : RGB := ∑ k : Fin 3, f k p • e k
  refine ⟨φ, ?_, ?_⟩
  · intro i
    change ContDiffOn ℝ ∞ (fun y => ∑ k : Fin 3, (f k ∘ A.projection i) y • e k) (A.domain i)
    exact ContDiffOn.sum (fun k _ => ((hf k) i).smul contDiffOn_const)
  · intro i z hz v
    let w : RGB := Geometry.GG37.nativeColour A V B i (s.val i z ![v])
    let d (k : Fin 3) := fderiv ℝ (f k ∘ A.projection i) z
    have hd (k : Fin 3) : DifferentiableAt ℝ (f k ∘ A.projection i) z :=
      (((hf k) i).contDiffAt ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp)
    have hDeriv : HasFDerivAt (φ ∘ A.projection i)
        (∑ k : Fin 3, (d k).smulRight (e k)) z := by
      change HasFDerivAt (fun y => ∑ k : Fin 3, (f k ∘ A.projection i) y • e k) _ z
      exact HasFDerivAt.fun_sum (fun k _ => (hd k).hasFDerivAt.smul_const (e k))
    have hRead (k : Fin 3) : d k v = e.repr w k := by
      change fderiv ℝ (f k ∘ A.projection i) z v = _
      rw [hF k i z hz v, oneForm_apply, Complex.ofReal_re]
      have hSlot : (fun _ : Fin 1 => v) = (![v] : Fin 1 → A.Model) := by
        funext j
        fin_cases j
        rfl
      rw [hSlot]
      change inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ k) w =
        (EuclideanSpace.basisFun (Fin 3) ℝ).repr w k
      rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_repr]
    change fderiv ℝ (φ ∘ A.projection i) z v = w
    rw [hDeriv.fderiv, ContinuousLinearMap.sum_apply]
    simp only [ContinuousLinearMap.smulRight_apply, hRead]
    exact e.sum_repr w

#print axioms colour_primitive

end Knot036.Coh
end
