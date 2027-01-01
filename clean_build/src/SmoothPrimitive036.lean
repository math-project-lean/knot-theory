import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import NativeStokes036
import SegmentEdge036
import EvalT036
import TwoGauge036
import AbsRead036
import MiddleTrace036
import TopLine036
import SquareLaws036
import TraceInduction036
import PrismLifts036
import OffEvaluation036
import SplitTop036
import RelativeSpan036
import LiftCycle036
import ExtendScalar036
import CompactSimplex036
import ExceptionalSquare036
import PathCochain036
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Pairing
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
open Knot036.Chains OX07 SC24 SC22R1 SC25
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open scoped Manifold
open P040DG11 P040OriginalX DG01.RationalCap
local instance (X : SSet.{0}) (i : ℕ) : AddCommGroup (SC20Actual.Cochain X i) :=
  inferInstanceAs (AddCommGroup (((X.chainComplex rationalCoeff).X i) ⟶ complexCoeff))

open Knot036.Forms
variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}

private def readerOne (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    (E [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] E →L[ℝ] ℂ := by
  refine (show (E [⋀^Fin 1]→L[ℝ] ℂ) →ₗ[ℝ] E →L[ℝ] ℂ from {
    toFun := SC03.complexOneCovector
    map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl
    map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl }).mkContinuous 1 ?_
  intro A
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have h := A.le_opNorm (fun _ => v)
  rw [Fin.prod_univ_one] at h
  exact h

theorem chart_potential (I : OX04Input N) (a : InvariantForm N 1)
    (b : Cs (ordinarySSet (M:=M)) 0)
    (h : cochainPullback (nativeInclusion N) 1 (cochainD _ 0 b) = integration N I 1 a)
    (i : N.Chart) :
    ContDiffOn ℝ ∞ (potential b ∘ N.projection i) (N.domain i) ∧
      ∀ z ∈ N.domain i, HasFDerivAt (potential b ∘ N.projection i)
        (SC03.complexOneCovector (a.coefficient i z)) z := by
  apply segment_potential (N.domain_open i)
    (fun z => SC03.complexOneCovector (a.coefficient i z))
    ((readerOne N.Model).contDiff.comp_contDiffOn (a.smooth i))
  intro x hx
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp ((N.domain_open i).mem_nhds hx)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : x + t • (y-x) ∈ N.domain i := by
    apply hball
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
      ((dist_eq_norm y x) ▸ (Metric.mem_ball.mp hy))
  have he := edge_value I a b h (lineEdge N i x y hm)
  rw [line_integral,line_read,line_read] at he
  have h1 : (Convexity.StdSimplex.single (R:=ℝ) (1:Fin 2)).weights 1 = 1 := by simp
  have h0 : (Convexity.StdSimplex.single (R:=ℝ) (0:Fin 2)).weights 1 = 0 := by simp
  rw [h1,h0,one_smul,zero_smul,add_zero,add_sub_cancel] at he
  exact he

theorem real_primitive (I : OX04Input N) (D : OX04DRInput N I)
    (h1 : Subsingleton (HC (ordinarySSet (M:=M)) 1))
    (a : InvariantForm N 1) (ha : OX07.Closed N a) :
    ∃ f : M → ℝ, Knot036.Box.SmoothScalar N f ∧
      ∀ i z, z ∈ N.domain i → ∀ v, fderiv ℝ (f ∘ N.projection i) z v =
      (a.coefficient i z (fun _ => v)).re := by
  obtain ⟨b,hb⟩ := exact_primitive I a ha h1 D
  refine ⟨fun p => (potential b p).re,?_,?_⟩
  · intro i
    exact Complex.reCLM.contDiff.comp_contDiffOn (chart_potential I a b hb i).1
  · intro i z hz v
    have he := Complex.reCLM.hasFDerivAt.comp z ((chart_potential I a b hb i).2 z hz)
    exact DFunLike.congr_fun he.fderiv v

#print axioms chart_potential
#print axioms real_primitive
end Knot036.Pairing
end
