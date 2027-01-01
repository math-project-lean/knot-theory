import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeMetricPairCalculus
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
SOURCE local metric regularity lemma; proof credit is determined by the
exact source build and recursive owner audit bound in its qualification receipt.

The actual quadratic evaluation of any existing SmoothMetric is smooth on
its genuine tangent bundle. A fixed actual tangent trivialization gives
smooth constant fields and joint fibre coordinates. The existing metric
pairing theorem supplies their Gram coefficients; finite bilinearity then
gives the joint quadratic statement. No moving preferred frame, artificial
tangent trivialization or new metric-regularity assumption is introduced.

The chosen nativeMetricPair_contMDiffAt API has existing same-source callers
with recursive standard-axiom audit. The original direct parent source body
was not present in the selected local restore when this draft was written;
that boundary is recorded separately, not promoted to a new source review.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Filter Manifold
open scoped Topology Manifold ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261110.SourceSmoothMetricQuadratic
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]

def fixedTangentConstant (a : M) (v : Model n) (q : M) : TangentSpace (𝓡 n) q :=
  (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).symmL ℝ q v

/-- This uses the actual mathlib trivialization and its inverse identities,
without a separate nativeFixedBundleConstant parent. -/
theorem fixedTangentConstant_contMDiffAt (a q : M) (v : Model n)
    (hq : q ∈ (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).baseSet) :
    ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
      (fun y => (⟨y,fixedTangentConstant a v y⟩ : TangentBundle (𝓡 n) M)) q := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  apply (e.contMDiffAt_iff
    (f := fun y => (⟨y,fixedTangentConstant a v y⟩ : TangentBundle (𝓡 n) M))
    (x₀ := q) (e.mem_source.mpr hq)).mpr
  refine ⟨contMDiffAt_id,?_⟩
  apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with y hy
  exact ((e.continuousLinearMapAt_apply_of_mem ℝ hy (e.symmL ℝ y v)).symm).trans
    (e.continuousLinearMapAt_symmL hy v)

def fixedTangentCoordinate (a : M) (z : TangentBundle (𝓡 n) M) : Model n :=
  ((trivializationAt (Model n) (TangentSpace (𝓡 n)) a) z).2

theorem fixedTangentCoordinate_contMDiffAt (a : M) (z : TangentBundle (𝓡 n) M)
    (hz : z.proj ∈ (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).baseSet) :
    ContMDiffAt (𝓡 n).tangent 𝓘(ℝ,Model n) ∞ (fixedTangentCoordinate a) z := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  exact ((e.contMDiffAt_iff (f := id) (x₀ := z)
    (e.mem_source.mpr hz)).mp contMDiffAt_id).2

theorem fixedTangent_reconstruct (a : M) (z : TangentBundle (𝓡 n) M)
    (hz : z.proj ∈ (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).baseSet) :
    (∑ i : Fin n, fixedTangentCoordinate a z i •
      fixedTangentConstant a (EuclideanSpace.basisFun (Fin n) ℝ i) z.proj) = z.2 := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  have hsum : (∑ i : Fin n, fixedTangentCoordinate a z i •
      EuclideanSpace.basisFun (Fin n) ℝ i) = fixedTangentCoordinate a z := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (fixedTangentCoordinate a z)
  calc
    _ = e.symmL ℝ z.proj (∑ i : Fin n, fixedTangentCoordinate a z i •
        EuclideanSpace.basisFun (Fin n) ℝ i) := by
      simp only [map_sum,map_smul,fixedTangentConstant,e]
    _ = e.symmL ℝ z.proj (fixedTangentCoordinate a z) := congrArg (e.symmL ℝ z.proj) hsum
    _ = e.symmL ℝ z.proj (e.continuousLinearMapAt ℝ z.proj z.2) := by
      apply congrArg (e.symmL ℝ z.proj)
      exact (e.continuousLinearMapAt_apply_of_mem ℝ hz z.2).symm
    _ = z.2 := e.symmL_continuousLinearMapAt hz z.2

theorem smoothMetricQuadratic_fixedChart (g : SmoothMetric (n := n) M)
    (a : M) (z : TangentBundle (𝓡 n) M)
    (hz : z.proj ∈ (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).baseSet) :
    g.tensor z.proj z.2 z.2 =
      ∑ i : Fin n, ∑ j : Fin n,
        (fixedTangentCoordinate a z i * fixedTangentCoordinate a z j) *
          g.tensor z.proj
            (fixedTangentConstant a (EuclideanSpace.basisFun (Fin n) ℝ i) z.proj)
            (fixedTangentConstant a (EuclideanSpace.basisFun (Fin n) ℝ j) z.proj) := by
  calc
    _ = g.tensor z.proj
        (∑ i : Fin n, fixedTangentCoordinate a z i •
          fixedTangentConstant a (EuclideanSpace.basisFun (Fin n) ℝ i) z.proj)
        (∑ i : Fin n, fixedTangentCoordinate a z i •
          fixedTangentConstant a (EuclideanSpace.basisFun (Fin n) ℝ i) z.proj) :=
      congrArg (fun v : TangentSpace (𝓡 n) z.proj => g.tensor z.proj v v)
        (fixedTangent_reconstruct a z hz).symm
    _ = _ := by
      simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [g.symmetric z.proj]

/-- Joint smoothness of the SAME actual quadratic tensor evaluation.
This is the generic receiver needed by actual metric pullback/gluing. -/
theorem smoothMetricQuadratic_contMDiff (g : SmoothMetric (n := n) M) :
    ContMDiff (𝓡 n).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 n) M => g.tensor z.proj z.2 z.2) := by
  intro z
  let a := z.proj
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  have ha : a ∈ e.baseSet := mem_baseSet_trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  have hproj : ContMDiffAt (𝓡 n).tangent (𝓡 n) ∞
      (fun w : TangentBundle (𝓡 n) M => w.proj) z :=
    (contMDiff_proj _).contMDiffAt
  have hcoord (i : Fin n) : ContMDiffAt (𝓡 n).tangent 𝓘(ℝ,ℝ) ∞
      (fun w => fixedTangentCoordinate a w i) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp_contMDiffAt
      (fixedTangentCoordinate_contMDiffAt a z ha)
  have hgram (i j : Fin n) : ContMDiffAt (𝓡 n).tangent 𝓘(ℝ,ℝ) ∞
      (fun w : TangentBundle (𝓡 n) M => g.tensor w.proj
        (fixedTangentConstant a (EuclideanSpace.basisFun (Fin n) ℝ i) w.proj)
        (fixedTangentConstant a (EuclideanSpace.basisFun (Fin n) ℝ j) w.proj)) z :=
    (nativeMetricPair_contMDiffAt g
      (fixedTangentConstant a (EuclideanSpace.basisFun (Fin n) ℝ i))
      (fixedTangentConstant a (EuclideanSpace.basisFun (Fin n) ℝ j)) a
      (fixedTangentConstant_contMDiffAt a a _ ha)
      (fixedTangentConstant_contMDiffAt a a _ ha)).comp z hproj
  have hsum : ContMDiffAt (𝓡 n).tangent 𝓘(ℝ,ℝ) ∞
      (fun w : TangentBundle (𝓡 n) M => ∑ i : Fin n, ∑ j : Fin n,
        (fixedTangentCoordinate a w i * fixedTangentCoordinate a w j) *
          g.tensor w.proj
            (fixedTangentConstant a (EuclideanSpace.basisFun (Fin n) ℝ i) w.proj)
            (fixedTangentConstant a (EuclideanSpace.basisFun (Fin n) ℝ j) w.proj)) z := by
    apply contMDiffAt_finsetSum
    intro i _
    apply contMDiffAt_finsetSum
    intro j _
    exact ((hcoord i).mul (hcoord j)).mul (hgram i j)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hproj.continuousAt.eventually (e.open_baseSet.mem_nhds ha)] with w hw
  exact smoothMetricQuadratic_fixedChart g a w hw

#print axioms fixedTangentConstant_contMDiffAt
#print axioms fixedTangentCoordinate_contMDiffAt
#print axioms smoothMetricQuadratic_contMDiff
end KnotHolonomy.ContractRevision20261110.SourceSmoothMetricQuadratic
end
