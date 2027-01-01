import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01Speed
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel


theorem halfspace_covector_normal_formula (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
    (hcone : ∀ v, 0 ≤ v.ofLp 0 → 0 ≤ L v) (v : EuclideanSpace ℝ (Fin 4)) :
    L v = v.ofLp 0 * L (WithLp.toLp 2 (Pi.single (0 : Fin 4) 1)) := by
  let e : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Pi.single (0 : Fin 4) 1)
  have he : e.ofLp 0 = 1 := Pi.single_eq_same (M := fun _ : Fin 4 => ℝ) (0 : Fin 4) 1
  have hk : ∀ z : EuclideanSpace ℝ (Fin 4), z.ofLp 0 = 0 → L z = 0 := by
    intro z hz
    have hp := hcone z (by rw [hz])
    have hm := hcone (-z) (by change 0 ≤ -(z.ofLp 0); rw [hz]; norm_num)
    rw [map_neg] at hm
    linarith
  have hzero : (v - v.ofLp 0 • e).ofLp 0 = 0 := by
    change v.ofLp 0 - v.ofLp 0 * e.ofLp 0 = 0
    rw [he]; ring
  have hh := hk (v - v.ofLp 0 • e) hzero
  rw [map_sub, map_smul] at hh
  change L v - v.ofLp 0 * L e = 0 at hh
  linarith

theorem actualScalarCoordinateDerivative_inward_nonneg (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (f : CapFilledCarrier x d n → ℝ) (p : CapFilledCarrier x d n)
    (hp : p ∈ actualBoundary x d n hn) (hf0 : f p = 0) (hfpos : ∀ q, 0 ≤ f q) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    MDifferentiableAt (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ) f p →
    ∀ v : EuclideanSpace ℝ (Fin 4), 0 ≤ v.ofLp 0 → 0 ≤ actualScalarCoordinateDerivative x d n hn f p v := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  intro hdiff v hv
  let I := modelWithCornersEuclideanHalfSpace 4
  let a := extChartAt I p p
  have hd := actualScalarCoordinateDerivative_hasFDeriv x d n hn f p hdiff
  have ha : a.ofLp 0 = 0 := by
    have h := ModelWithCorners.isBoundaryPoint_iff.mp ((actualBoundary_model_readback x d n hn p).mp hp)
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
    exact h.symm
  have hi : (extChartAt I p).symm a = p := (extChartAt I p).left_inv (by
    simpa only [extChartAt, OpenPartialHomeomorph.extend_source] using mem_chart_source (EuclideanHalfSpace 4) p)
  have hz : writtenInExtChartAt I (modelWithCornersSelf ℝ ℝ) p f a = 0 := by
    change f ((extChartAt I p).symm a) = 0
    rw [hi,hf0]
  have hpos : ∀ z, 0 ≤ writtenInExtChartAt I (modelWithCornersSelf ℝ ℝ) p f z := by
    intro z
    exact hfpos _
  have hr : Set.range I = {z : EuclideanSpace ℝ (Fin 4) | 0 ≤ z.ofLp 0} := by
    ext z
    exact ⟨fun ⟨q,hq⟩ => hq ▸ q.property, fun hz => ⟨⟨z,hz⟩,rfl⟩⟩
  rw [hr] at hd
  exact halfspace_differential_nonneg _ _ a ha hz hpos hd v hv

theorem actualScalarDerivative_coordinate_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (f : CapFilledCarrier x d n → ℝ) (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ∀ v : TangentSpace (modelWithCornersEuclideanHalfSpace 4) p,
      actualScalarCoordinateDerivative x d n hn f p (tangentSpaceCastModel (modelWithCornersEuclideanHalfSpace 4) p v) =
        actualScalarDerivativeOnVector x d n hn f p v := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  intro v
  unfold actualScalarCoordinateDerivative actualScalarDerivativeOnVector
  dsimp only
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]

theorem actualLocalInwardVector_candidate_speed_pos (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) (p : CapFilledCarrier x d n)
    (hp : p ∈ actualBoundary x d n hn) (hs : p ∈ actualBoundaryChartSource x d n hn i) :
    0 < actualScalarDerivativeOnVector x d n hn (actualBoundaryDefiningCandidate x d n hn) p
      (actualLocalInwardVector x d n hn i p) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let v := tangentSpaceCastModel I p (actualLocalInwardVector x d n hn i p)
  let Li := actualScalarCoordinateDerivative x d n hn (actualBoundaryChartHeight x d n hn i) p
  let Lr := actualScalarCoordinateDerivative x d n hn (actualBoundaryDefiningCandidate x d n hn) p
  let e : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Pi.single (0 : Fin 4) 1)
  have hi : ∀ z, 0 ≤ z.ofLp 0 → 0 ≤ Li z := actualScalarCoordinateDerivative_inward_nonneg x d n hn _ p hp
    (actualBoundaryChartHeight_zero x d n hn i p hp hs) (actualBoundaryChartHeight_nonneg x d n hn i)
    ((((actualBoundaryChartHeight_smoothOn x d n hn i) p hs).contMDiffAt
      ((SourceCapFilledChartedSpace.capFilledChartAt x d n hn i.val.val).open_source.mem_nhds hs)).mdifferentiableAt (by simp))
  have hr : ∀ z, 0 ≤ z.ofLp 0 → 0 ≤ Lr z := actualScalarCoordinateDerivative_inward_nonneg x d n hn _ p hp
    (actualBoundaryDefiningCandidate_zero x d n hn p hp) (actualBoundaryDefiningCandidate_nonneg x d n hn)
    ((actualBoundaryDefiningCandidate_smooth x d n hn).mdifferentiable (by simp) p)
  have hai : 0 < Li e := actualBoundaryChartHeight_inward_derivative_positive x d n hn i p hp hs
  have har : 0 < Lr e := actualBoundaryDefiningCandidate_inward_derivative_pos x d n hn p hp
  have hunit : Li v = 1 := by
    rw [actualScalarDerivative_coordinate_readback]
    exact actualLocalInwardVector_own_height_unit x d n hn i p hs
  have hfi := halfspace_covector_normal_formula Li hi v
  have hv : 0 < v.ofLp 0 := by
    by_contra h
    have hnon := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hai.le
    rw [← hfi,hunit] at hnon
    norm_num at hnon
  have hfr := halfspace_covector_normal_formula Lr hr v
  rw [← actualScalarDerivative_coordinate_readback]
  change 0 < Lr v
  rw [hfr]
  exact mul_pos hv har

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualLocalInwardVector_candidate_speed_pos
