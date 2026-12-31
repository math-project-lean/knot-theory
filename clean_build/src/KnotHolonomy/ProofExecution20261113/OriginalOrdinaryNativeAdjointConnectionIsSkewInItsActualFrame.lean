import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeStabilizerActsOnItsWeightedHighChart
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
import KnotHolonomy.ProofExecution20261113.AdjointUnitaryFrame
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalASDDataToCoulombQuotient

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryNativeAdjointConnectionIsSkewInItsActualFrame

universe u

open private smooth_test_through from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private adjointSection_contMDiffAt_iff_endSection adjoint_end_nativeDerivative_eq from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeStabilizerActsOnItsWeightedHighChart
open private native_end_section_norm_square_derivative from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets

private theorem polarize {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : V →L[ℝ] V) (h : ∀ x, inner ℝ x (L x) = 0) (x y : V) :
    inner ℝ (L x) y + inner ℝ x (L y) = 0 := by
  have hxy := h (x + y)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h x, h y] at hxy
  rw [real_inner_comm y (L x)]
  linarith only [hxy]

private theorem read_square_derivative {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {g : Model 4 → V} {z : Model 4} (hg : DifferentiableAt ℝ g z) (v : Model 4) :
    fderiv ℝ (fun w => ‖g w‖^2) z v = 2 * inner ℝ (g z) (fderiv ℝ g z v) := by
  rw [hg.hasFDerivAt.norm_sq.fderiv]
  simp only [two_nsmul, two_mul, _root_.add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]

theorem the_same_native_adjoint_connection_is_skew_in_every_actual_ordinary_read :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ a : ASDGeometry.Complement G,
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
      let read := fun (Y : ASDAdjoint.Section E) (z : Model 4) =>
        T.continuousLinearMapAt ℝ (χ.symm z) (Y (χ.symm z))
      ∀ B : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V,
        (∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
          ContDiffOn ℝ ∞ (read Y) U ∧
          ∀ z ∈ U, ∀ v : Model 4,
            fderiv ℝ (read Y) z v + B z v (read Y z) =
              T.continuousLinearMapAt ℝ (χ.symm z) (S.nativeAdjoint.val Y (χ.symm z)
                (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) χ.symm z v))) →
        ∀ z ∈ U, ∀ (v : Model 4) (x y : V),
          inner ℝ (B z v x) y + inner ℝ x (B z v y) = 0 := by
  classical
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J V
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro a χ T U read B hB z hz v
  let q := χ.symm z
  have hq : q ∈ T.baseSet := hz.2
  have hχ := ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a) z hz.1).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz.1)
  have hU : U ∈ 𝓝 z :=
    inter_mem ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz.1)
      (hχ.continuousAt (T.open_baseSet.mem_nhds hq))
  apply polarize (B z v)
  intro x
  obtain ⟨Y, hY, hYq⟩ := smooth_test_through (F := V) (E := ASDAdjoint.Fiber E)
    q (T.symmL ℝ q x)
  have hs : ASDAdjoint.SmoothSection E J Y := hY
  have hx : read Y z = x := by
    change T.continuousLinearMapAt ℝ q (Y q) = x
    rw [hYq]
    exact T.continuousLinearMapAt_symmL hq x
  let Y' : ASDWeightedGauge.EndSection E := fun p => (Y p).val
  have hs' : ASDWeightedGauge.SmoothEndSection E S.endGeometry Y' :=
    fun p => (adjointSection_contMDiffAt_iff_endSection E J S.endGeometry Y p).mp (hs p)
  obtain ⟨hQ, hdQ⟩ := native_end_section_norm_square_derivative S Y' hs'
  let Q := fun p : ASDGeometry.Complement G => ‖Y' p‖^2
  have hmap (p : ASDGeometry.Complement G) (hp : p ∈ T.baseSet) (r : ASDAdjoint.Fiber E p) :
      T.continuousLinearMapAt ℝ p r = T.continuousLinearEquivAt ℝ p hp r := by
    rw [T.continuousLinearMapAt_apply_of_mem ℝ hp]
    rfl
  have heq : (fun w => ‖read Y w‖^2) =ᶠ[𝓝 z] Q ∘ χ.symm := by
    filter_upwards [hU] with w hw
    change ‖T.continuousLinearMapAt ℝ (χ.symm w) (Y (χ.symm w))‖^2 = ‖Y' (χ.symm w)‖^2
    rw [hmap (χ.symm w) hw.2]
    exact congrArg (fun r : ℝ => r^2)
      (AdjointUnitaryFrame.trivialization_norm E J a (χ.symm w) hw.2 (Y (χ.symm w)))
  let t := mfderiv 𝓘(ℝ,Model 4) (𝓡 4) χ.symm z v
  have hchain := mvfderiv_comp_apply (f := (χ.symm : Model 4 → ASDGeometry.Complement G))
    (g := Q) z ((hQ q).mdifferentiableAt (by simp)) (hχ.mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] at hchain
  have hder : fderiv ℝ (Q ∘ χ.symm) z v = mvfderiv (𝓡 4) Q q t := hchain
  have hDE := adjoint_end_nativeDerivative_eq E J S.endGeometry S.reference.val.val
    S.nativeAdjoint S.nativeEnd Y hs q t
  have hi : inner ℝ (Y' q) (S.nativeEnd.val Y' q t) =
      inner ℝ (read Y z) (fderiv ℝ (read Y) z v + B z v (read Y z)) := by
    rw [(hB Y hs).2 z hz v]
    change inner ℝ (Y q).val (S.nativeEnd.val (fun p => (Y p).val) q t) = _
    rw [← hDE]
    change inner ℝ (Y q) (S.nativeAdjoint.val Y q t) =
      inner ℝ (T.continuousLinearMapAt ℝ q (Y q))
        (T.continuousLinearMapAt ℝ q (S.nativeAdjoint.val Y q t))
    rw [hmap q hq, hmap q hq]
    exact (AdjointUnitaryFrame.trivialization_inner E J a q hq (Y q)
      (S.nativeAdjoint.val Y q t)).symm
  have hd : DifferentiableAt ℝ (read Y) z :=
    (((hB Y hs).1 z hz).contDiffAt hU).differentiableAt (by simp)
  have he : 2 * inner ℝ (read Y z) (fderiv ℝ (read Y) z v) =
      2 * inner ℝ (read Y z) (fderiv ℝ (read Y) z v + B z v (read Y z)) := by
    rw [← read_square_derivative hd v, heq.fderiv_eq, hder]
    exact (hdQ q t).trans (congrArg (fun r : ℝ => 2 * r) hi)
  rw [inner_add_right, hx] at he
  linarith only [he]

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryNativeAdjointConnectionIsSkewInItsActualFrame
