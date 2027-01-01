import NaturalLine
import K036TargetReadbacks
import KnotHolonomy.ContractRevision20261029.NativeNormalTopFormPullback
import KnotHolonomy.ContractRevision20261030.ActualRegularOriginalHighFredholm
import ColumnDiagonal
import CurvatureSums
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A12
import Lean.Elab.BuiltinCommand
import Lean.Elab.Term
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.Map
import P053FirstJetCoercivity
import P053IncomingAdjointReadback
import P053N12OriginalNativeCompleteness
import P053OutgoingAdjointReadback
import P037OriginalCalibratedCopyData
import P053IncomingBallChartMeasure
import P053IncomingCylinderOrientation
import P053N12CompactWeightSameQReadbacks
import P053N12OriginalActualWeightMatching
import P053ProductCoefficientReadback
import P053RefinedHodgeDescent
import P053TailChartMeasure
import OriginalProductInstances
import P053N12OriginalChannelDifferential
import P053OrientedChartMeasure
import P053RefinedCoarseSquare
import P053RefinedSignedCore
import RotationIndex
import K036ForwardSource
import P053N12OriginalCoreDefect
import K036PhysicalMixed
import PullOne
import TargetOffCap
import SourceOffCap
import PointSymbol
noncomputable section
namespace Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeInvariantSmoothing NativePositiveWeights P036OriginalTargetDensity
open P053N12OriginalChannelDifferential P043ChannelMeasureTransport
open Filter Set
open scoped BigOperators ContDiff Topology RealInnerProductSpace InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1820000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 10300
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
universe u v w s
variable (D : OriginalNativeAnalyticChannel.{u,v})
    (S : OriginalNativeAnalyticChannel.{w,s})
    (i : D.atlas.Chart) (x : D.atlas.Model) (j : S.atlas.Chart) (y : S.atlas.Model)
    (L : D.atlas.Model ≃L[ℝ] S.atlas.Model) (J : S.colour j ≃ₗᵢ[ℝ] D.colour i)
local notation "DA" => D.atlas
local notation "SA" => S.atlas
local notation "DW" => coreEquiv (D.ordered 1).toNativeLinearTransport D.weight
local notation "SW" => coreEquiv (S.ordered 1).toNativeLinearTransport S.weight
local notation "i1" => NativeOrdered (DA).dimension 1 (D.colour i)
local notation "ij" => (DA).projection i x
local notation "jy" => (SA).projection j y

theorem normalize_line {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (J : V ≃ₗᵢ[ℝ] W)
    (a : V) (u : W) (v : V) (c d m n : ℝ) (hn : 0 < n)
    (hw : c ≠ 0 → m = n) (hd : c = 0 → d = 0)
    (he : J.symm u = c • v + d • (n • a)) :
    m⁻¹ • u - d • J a = J (c • n⁻¹ • v) := by
  apply J.symm.injective
  rw [map_sub, map_smul, map_smul, he, J.symm_apply_apply, J.symm_apply_apply]
  by_cases h : c = 0
  · simp only [h,hd h,zero_smul,add_zero,smul_zero,sub_zero]
  · rw [hw h,smul_add,smul_comm n⁻¹ c,smul_comm n⁻¹ d,inv_smul_smul₀ hn.ne',add_sub_cancel_right]

theorem jet_gap
    (BL : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
    (CL : NativeAdjointLaws S.atlas S.atlasLaws S.colour S.adjoint)
    (hx : x ∈ (DA).domain i) (hy : y ∈ (SA).domain j)
    (e : Fin (SA).dimension ≃ Fin (DA).dimension)
    (hg : ∀ v w, S.metric.tensor j y (L v) (L w) = D.metric.tensor i x v w)
    (hstar : StarCopy D.hodge i x S.hodge j y L J)
    (f : D.Base → ℝ) (hf : ∀ p, 0 ≤ f p)
    (s : S.SourceCore) (r : D.SourceCore) (t : D.TargetCore)
    (hw : f (ij) ≠ 0 → D.weight.val (ij) = S.weight.val (jy))
    (he : ∀ v w, J.symm (orderedCovariantTensor D.connection i (((DW) r).val i) x ![v,w]) =
      f (ij) • orderedCovariantTensor S.connection j (((SW) s).val j) y ![L v,L w] +
      slope D f i x v • (((SW) s).val j y ![L w]))
    (hobs : observe D i x t =
      let u := observe S j y (nativeCore S CL s)
      f (ij) • (J u.1, P030GG42Retained.alternatingPullbackEquiv 2 L J u.2)) :
    SymbolAt D (nativeCore D BL r - t) f (ij) (sourceEnergy S 0 s (jy)) := by
  let a : i1 := J.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    ((s.val j y).compContinuousLinearMap (fun _ => L.toContinuousLinearMap))
  have ha (v : (DA).Model) : a ![v] = J (s.val j y ![L v]) := by
    change J (s.val j y (fun k => L (![v] k))) = _
    have hh : (fun k : Fin 1 => L (![v] k)) = ![L v] := by funext b; fin_cases b; rfl
    rw [hh]
  refine ⟨i,x,a,hx,rfl,?_,?_⟩
  · let Q := (D.weight.val (ij))⁻¹ • orderedCovariantTensor D.connection i (((DW) r).val i) x
    let P := (S.weight.val (jy))⁻¹ • orderedCovariantTensor S.connection j (((SW) s).val j) y
    have hp : observe S j y (nativeCore S CL s) = project S.metric S.hodge j y P :=
      projected S.connection S.metric S.hodge j y S.atlasLaws CL S.reference_smooth
        S.lc_smooth S.actual_first_covariant (S.ordered 0) (S.ordered 1) (S.ordered 2)
        S.alternating2 S.hodgeLaws S.weight s hy
    have hq : observe D i x (nativeCore D BL r) = project D.metric D.hodge i x Q :=
      projected D.connection D.metric D.hodge i x D.atlasLaws BL D.reference_smooth
        D.lc_smooth D.actual_first_covariant (D.ordered 0) (D.ordered 1) (D.ordered 2)
        D.alternating2 D.hodgeLaws D.weight r hx
    have hzero (h : f (ij) = 0) : slope D f i x = 0 := by
      have H : IsLocalMin (fun b => f ((DA).projection i b)) x :=
        Filter.Eventually.of_forall fun b => h.le.trans (hf ((DA).projection i b))
      exact H.fderiv_eq_zero
    have hread (v w : (DA).Model) :
        (Q - firstProduct (slope D f i x) a) ![v,w] = J ((f (ij) • P) ![L v,L w]) := by
      rw [ContinuousMultilinearMap.sub_apply,firstProduct_apply]
      have hh : (fun k : Fin 1 => ![v,w] k.succ) = ![w] := by funext b; fin_cases b; rfl
      rw [hh,ha]
      exact normalize_line J (s.val j y ![L w]) _ _ _ _ _ _ (S.weight.pos _) hw
        (fun h => by rw [hzero h]; rfl) (he v w)
    have hmove := projection_copy D.metric D.hodge i x S.metric S.hodge j y L J hx hy e hg hstar
      _ _ hread
    rw [map_sub, map_smul (project S.metric S.hodge j y) (f (ij)) P, Prod.smul_fst, Prod.smul_snd, map_smul J, map_smul (P030GG42Retained.alternatingPullbackEquiv 2 L J)] at hmove
    change observe D i x (nativeCore D BL r) - observe D i x t = _
    rw [hq,hobs,hp]
    exact (sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact sub_eq_iff_eq_add.mp hmove))
  · rw [source_zero_energy S s j y hy]
    exact value_copy D S i x j y L J hx hy e hg a (s.val j y) ha

#print axioms normalize_line
#print axioms jet_gap
end Knot036.Cutoff
end
