import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationScalarExpansion

universe u v w

/-- The actual finite coordinate expansion of a real multilinear tensor.
The supplied coordinate identity is used literally at each input vector. -/
theorem same_real_multilinear_tensor_has_its_finite_coordinate_expansion
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p n : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => E) ℝ)
    (e : Fin n → E) (v : Fin p → E) (d : Fin p → Fin n → ℝ)
    (hv : ∀ j, v j = ∑ i, d j i • e i) :
    T v = ∑ β : Fin p → Fin n, (∏ j, d j (β j)) * T (fun j => e (β j)) := by
  classical
  have heq : v = fun j => ∑ i, d j i • e i := funext hv
  rw [heq]
  calc
    T (fun j => ∑ i, d j i • e i) =
        ∑ β : Fin p → Fin n, T (fun j => d j (β j) • e (β j)) :=
      T.toMultilinearMap.map_sum (fun j i => d j i • e i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro β _
      simpa only [smul_eq_mul] using
        T.map_smul_univ (fun j => d j (β j)) (fun j => e (β j))

/-- The finite coordinate expansion acts on an unchanged measured row through
one fixed continuous linear map. Only the scalar coefficients vary. -/
def scalarCoordinateAction
    {V : Type v} {Z : Type w}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (p : ℕ) (α : Fin p → Fin 4) (L : V →L[ℝ] Z)
    (c : ((Fin p → Fin 4) → ℝ) × (Fin 4 → EuclideanSpace ℝ (Fin 4))) :
    V →L[ℝ] Z :=
  (∑ β : Fin p → Fin 4, c.1 β * ∏ j, c.2 (β j) (α j)) • L

/-- The same coordinate action is a continuous function of the anchored
real tensor coefficients and all four recovered coordinate covectors. -/
theorem scalarCoordinateAction_continuous
    {V : Type v} {Z : Type w}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (p : ℕ) (α : Fin p → Fin 4) (L : V →L[ℝ] Z) :
    Continuous (scalarCoordinateAction p α L) := by
  classical
  have hScalar : Continuous (fun c :
      ((Fin p → Fin 4) → ℝ) × (Fin 4 → EuclideanSpace ℝ (Fin 4)) =>
      ∑ β : Fin p → Fin 4, c.1 β * ∏ j, c.2 (β j) (α j)) := by
    apply continuous_finset_sum
    intro β _
    apply Continuous.mul ((continuous_apply β).comp continuous_fst)
    apply continuous_finset_prod
    intro j _
    exact (show EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ from
      PiLp.proj 2 (fun _ : Fin 4 => ℝ) (α j)).continuous.comp
        ((continuous_apply (β j)).comp continuous_snd)
  exact hScalar.fun_smul continuous_const

/-- A same smooth real tensor has measured anchored coordinate coefficients
on each original open chart neighbourhood. The zero extension is only a
proof device; on the neighbourhood it is the literal original chart read. -/
theorem same_smooth_real_tensor_has_measured_anchored_coefficients
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) (p : ℕ)
    (T : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial M ℝ) p)
    (hT : CovariantSobolev.SmoothTensor ℝ T)
    (a : M) (U : Set M) (hU : IsOpen U)
    (hSub : U ⊆ (extChartAt (𝓡 4) a).source) :
    ∃ c : M → (Fin p → Fin 4) → ℝ,
      AEStronglyMeasurable c μ ∧
      ∀ q ∈ U, ∀ β : Fin p → Fin 4,
        c q β = T q (fun j => chartFrame a (extChartAt (𝓡 4) a q) (β j)) := by
  classical
  let chart := extChartAt (𝓡 4) a
  let f (β : Fin p → Fin 4) (z : Model 4) : ℝ :=
    T (chart.symm z) (fun j => chartFrame a z (β j))
  let c (q : M) (β : Fin p → Fin 4) : ℝ := U.indicator (fun q => f β (chart q)) q
  have hC (β : Fin p → Fin 4) : AEStronglyMeasurable (fun q => c q β) μ := by
    apply (aestronglyMeasurable_indicator_iff hU.measurableSet).2
    have hf : ContinuousOn (f β) chart.target :=
      ((TrivialTensorChartSmoothness.original_smooth_iff_chart ℝ T).1 hT a β).continuousOn
    have hcomp : ContinuousOn (fun q => f β (chart q)) chart.source :=
      hf.comp (continuousOn_extChartAt a) (fun q hq => chart.map_source hq)
    exact (hcomp.mono hSub).aestronglyMeasurable hU.measurableSet
  refine ⟨c, (aemeasurable_pi_iff.mpr (fun β => (hC β).aemeasurable)).aestronglyMeasurable, ?_⟩
  intro q hq β
  dsimp only [c]
  rw [Set.indicator_of_mem hq]
  dsimp only [f]
  rw [chart.left_inv (hSub hq)]

/-- In a second countable space, measured restrictions on one open
neighbourhood of each point supply the unchanged global measured function. -/
theorem aestronglyMeasurable_of_same_local_open_restrictions
    {M : Type u} [TopologicalSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] (μ : Measure M)
    {Z : Type v} [TopologicalSpace Z] [TopologicalSpace.PseudoMetrizableSpace Z]
    (f : M → Z)
    (h : ∀ a : M, ∃ U : Set M, IsOpen U ∧ a ∈ U ∧
      AEStronglyMeasurable f (μ.restrict U)) :
    AEStronglyMeasurable f μ := by
  classical
  choose U hU ha hmeas using h
  obtain ⟨s, hs, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  letI : Countable s := hs.to_subtype
  have ht : (⋃ a : M, U a) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    exact Set.mem_iUnion.mpr ⟨a, ha a⟩
  have hglobal : AEStronglyMeasurable f (μ.restrict (⋃ a : s, U a)) :=
    AEStronglyMeasurable.iUnion (fun a : s => hmeas a)
  have heq : (⋃ a : s, U a) = Set.univ := by
    rw [Set.iUnion_subtype, hcover, ht]
  simpa only [heq, Measure.restrict_univ] using hglobal

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationScalarExpansion

section ActualCoordinateFrameExpansion


open Set Function Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CoordinateFrameExpansion

/-- Every actual tangent vector is the finite expansion in the same anchored
chartFrame, with coefficients given by the actual scalar coordinate
differentials. No assertion about the pointwise preferred chart selector is
made. -/
theorem the_same_actual_chartFrame_expands_every_tangent_vector
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M] (a q : M)
    (hq : q ∈ (extChartAt (𝓡 4) a).source) (v : TangentSpace (𝓡 4) q) :
    let d : Fin 4 → TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
      fun i => mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (fun p => (extChartAt (𝓡 4) a p) i) q;
    v = ∑ i : Fin 4, d i v • chartFrame a (extChartAt (𝓡 4) a q) i := by
  intro d
  let I := 𝓡 4
  let L : TangentSpace I q →L[ℝ] Model 4 := mfderiv I I (extChartAt I a) q
  let B : Model 4 →L[ℝ] TangentSpace I q :=
    mfderiv I I (extChartAt I a).symm (extChartAt I a q)
  have hq' : q ∈ (chartAt (Model 4) a).source := by
    simpa only [extChartAt_source] using hq
  have hBL : B.comp L = ContinuousLinearMap.id ℝ (TangentSpace I q) := by
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) hq
    rw [I.range_eq_univ,mfderivWithin_univ] at h
    exact h
  have hv : B (L v) = v := congrArg (fun f => f v) hBL
  have hCoords (i : Fin 4) : d i v = (L v) i := by
    let ev : Model 4 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) i
    have hComp : mfderiv I 𝓘(ℝ,ℝ) (ev ∘ extChartAt I a) q = ev.comp L := by
      rw [mfderiv_comp q ev.differentiableAt.mdifferentiableAt
        (mdifferentiableAt_extChartAt hq'),mfderiv_eq_fderiv,ev.fderiv]
      rfl
    exact congrArg (fun f => f v) hComp
  have hBasis : (∑ i : Fin 4, (L v) i • EuclideanSpace.basisFun (Fin 4) ℝ i) = L v := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (L v)
  calc
    v = B (L v) := hv.symm
    _ = B (∑ i : Fin 4, (L v) i • EuclideanSpace.basisFun (Fin 4) ℝ i) :=
      congrArg B hBasis.symm
    _ = ∑ i : Fin 4, (L v) i • B (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
      rw [map_sum]
      simp only [map_smul]
    _ = ∑ i : Fin 4, d i v • chartFrame a (extChartAt I a q) i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hCoords i]
      rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CoordinateFrameExpansion
end ActualCoordinateFrameExpansion
