import KnotHolonomy.ContractRevision20261020.PositiveWeightEndParameterDerivative
import KnotHolonomy.ContractRevision20261020.NativeSurfaceEndRegularity

/-! Exact point and differential identifications for the ORIGINAL end
inverse and full tubular inverse on the actual surface axis. The full tube
inverse includes the knot and is never replaced by its complement-only
totalization. These geometric identities retain the original time and angle. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter Topology
open scoped ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.ActualSurfaceEndTubeDerivative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry EndpointIndexContracts
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeSurfaceEndRegularity

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

def actualSurfaceEndChartCoordinates (C : AdaptedNormalChart G) (side : Bool) (z : Model 2) :
    Model 4 := C.chart.symm (Completion.surfaceMap d (surfaceEndParam d side z))

def actualNormalEndTubeCoordinates (C : AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) (y : Model 4) : Source :=
  (tubularDiffeomorph (endKnot (K := K) side)).symm
    (actualNormalEndParameter G C side anchor y).1

theorem original_surfaceEnd_ambient (side : Bool) (z : Model 2) (hz : 0 < z 1) :
    Completion.surfaceMap d (surfaceEndParam d side z) =
      openEndMap (d := d) side (endKnot (K := K) side (Circle.exp (z 0)),⟨z 1,hz⟩) := by
  rw [surfaceEndParam_eq_originalEnd side (⟨z,hz⟩ : positiveSurfaceParameter),
    actualOpenSurfaceEnd_ambient]
  cases side <;> rfl

theorem actualSurfaceEndChartCoordinates_contDiffAt
    (C : AdaptedNormalChart G) (side : Bool) (z : Model 2) (hz : 0 < z 1)
    (hp : Completion.surfaceMap d (surfaceEndParam d side z) ∈ C.chart.target) :
    ContDiffAt ℝ ∞ (actualSurfaceEndChartCoordinates G C side) z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  exact ((surfaceChartCoordinates_contMDiffAt G C _ hp).comp z
    (((surfaceEndParam_contMDiffOn G side) z hz).contMDiffAt
      (positiveSurfaceParameter.isOpen.mem_nhds hz))).contDiffAt

theorem original_surfaceEnd_chart_eventually
    (C : AdaptedNormalChart G) (side : Bool) (z : Model 2) (hz : 0 < z 1)
    (hp : Completion.surfaceMap d (surfaceEndParam d side z) ∈ C.chart.target) :
    ∀ᶠ y in 𝓝 z, 0 < y 1 ∧ Completion.surfaceMap d (surfaceEndParam d side y) ∈ C.chart.target := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  have hr := ((surfaceEndParam_contMDiffOn G side) z hz).contMDiffAt
    (positiveSurfaceParameter.isOpen.mem_nhds hz)
  have hc := G.surfaceEmbedding.contMDiff.continuous.continuousAt.comp hr.continuousAt
  filter_upwards [positiveSurfaceParameter.isOpen.mem_nhds hz,
    hc.preimage_mem_nhds (C.chart.open_target.mem_nhds hp)] with y hy hyC
  exact ⟨hy,hyC⟩

theorem actualSurfaceEndChartCoordinates_mem_endDomain
    (C : AdaptedNormalChart G) (side : Bool) (z : Model 2) (hz : 0 < z 1)
    (hp : Completion.surfaceMap d (surfaceEndParam d side z) ∈ C.chart.target) :
    actualSurfaceEndChartCoordinates G C side z ∈ actualNormalEndDomain G C side := by
  refine ⟨C.chart.map_target hp,?_⟩
  change C.chart (C.chart.symm _) ∈ actualEndOpen G side
  rw [C.chart.right_inv hp,original_surfaceEnd_ambient side z hz]
  exact mem_range_self _

theorem actualNormalEndParameter_surfaceEnd
    (C : AdaptedNormalChart G) (side : Bool) (anchor : actualNormalEndOpen G C side)
    (z : Model 2) (hz : 0 < z 1)
    (hp : Completion.surfaceMap d (surfaceEndParam d side z) ∈ C.chart.target) :
    actualNormalEndParameter G C side anchor (actualSurfaceEndChartCoordinates G C side z) =
      (endKnot (K := K) side (Circle.exp (z 0)),⟨z 1,hz⟩) := by
  apply (actualOpenEnd_isOpenEmbedding G side).injective
  rw [actualNormalEndParameter_openEnd G C side anchor
    (actualSurfaceEndChartCoordinates_mem_endDomain G C side z hz hp)]
  change C.chart (C.chart.symm _) = _
  rw [C.chart.right_inv hp]
  exact original_surfaceEnd_ambient side z hz

theorem fullTubeInverse_knot (L : Representative) (c : Circle) :
    (tubularDiffeomorph L).symm (L c) = (c,(0 : N2)) := by
  have hs : (c,(0 : N2)) ∈ (tubularHomeomorph L).source := by
    change ‖(0 : N2)‖ < tubeRadius L
    simpa only [norm_zero] using tubeRadius_pos L
  have h := (tubularHomeomorph L).left_inv hs
  rw [tubularHomeomorph_apply,tubeMap_zero] at h
  exact h

theorem actualNormalEndTubeCoordinates_surfaceEnd
    (C : AdaptedNormalChart G) (side : Bool) (anchor : actualNormalEndOpen G C side)
    (z : Model 2) (hz : 0 < z 1)
    (hp : Completion.surfaceMap d (surfaceEndParam d side z) ∈ C.chart.target) :
    actualNormalEndTubeCoordinates G C side anchor (actualSurfaceEndChartCoordinates G C side z) =
      (Circle.exp (z 0),(0 : N2)) := by
  unfold actualNormalEndTubeCoordinates
  rw [actualNormalEndParameter_surfaceEnd G C side anchor z hz hp,fullTubeInverse_knot]

theorem actualNormalEndTubeCoordinates_surfaceEnd_germ
    (C : AdaptedNormalChart G) (side : Bool) (anchor : actualNormalEndOpen G C side)
    (z : Model 2) (hz : 0 < z 1)
    (hp : Completion.surfaceMap d (surfaceEndParam d side z) ∈ C.chart.target) :
    (actualNormalEndTubeCoordinates G C side anchor ∘ actualSurfaceEndChartCoordinates G C side) =ᶠ[𝓝 z]
      (fun y : Model 2 => (Circle.exp (y 0),(0 : N2))) := by
  filter_upwards [original_surfaceEnd_chart_eventually G C side z hz hp] with y hy
  exact actualNormalEndTubeCoordinates_surfaceEnd G C side anchor y hy.1 hy.2

theorem actualNormalEndTubeCoordinates_surfaceEnd_contMDiffAt
    (C : AdaptedNormalChart G) (side : Bool) (anchor : actualNormalEndOpen G C side)
    (z : Model 2) (hz : 0 < z 1)
    (hp : Completion.surfaceMap d (surfaceEndParam d side z) ∈ C.chart.target) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffAt 𝓘(ℝ,Model 4) sourceModel ∞ (actualNormalEndTubeCoordinates G C side anchor)
      (actualSurfaceEndChartCoordinates G C side z) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let P := actualNormalEndParameter G C side anchor
  let q := actualSurfaceEndChartCoordinates G C side z
  have hP := actualNormalEndParameter_contMDiffAt G C side anchor
    (actualSurfaceEndChartCoordinates_mem_endDomain G C side z hz hp)
  have htarget : (P q).1 ∈ (tubularHomeomorph (endKnot (K := K) side)).target := by
    change (actualNormalEndParameter G C side anchor q).1 ∈ _
    rw [actualNormalEndParameter_surfaceEnd G C side anchor z hz hp]
    exact knotImage_subset_tubeImage _ (mem_range_self _)
  exact ((tubularHomeomorph_contMDiffOn_symm (endKnot (K := K) side) _ htarget).contMDiffAt
    ((tubularHomeomorph (endKnot (K := K) side)).open_target.mem_nhds htarget)).comp q
      (contMDiffAt_fst.comp q hP)

theorem actualNormalEndTubeCoordinates_surfaceEnd_derivative
    (C : AdaptedNormalChart G) (side : Bool) (anchor : actualNormalEndOpen G C side)
    (z : Model 2) (hz : 0 < z 1)
    (hp : Completion.surfaceMap d (surfaceEndParam d side z) ∈ C.chart.target) :
    let q := actualSurfaceEndChartCoordinates G C side z
    let v := fderiv ℝ (actualSurfaceEndChartCoordinates G C side) z (e 0)
    mfderiv 𝓘(ℝ,Model 4) sourceModel (actualNormalEndTubeCoordinates G C side anchor) q
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm v) =
      (mfderiv 𝓘(ℝ,Model 2) (𝓡 1) (fun y : Model 2 => Circle.exp (y 0)) z (e 0),(0 : N2)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let H := actualSurfaceEndChartCoordinates G C side
  let F := actualNormalEndTubeCoordinates G C side anchor
  have hH := (actualSurfaceEndChartCoordinates_contDiffAt G C side z hz hp).differentiableAt (by simp)
  have hF := (actualNormalEndTubeCoordinates_surfaceEnd_contMDiffAt G C side anchor z hz hp).mdifferentiableAt (by simp)
  have he := actualNormalEndTubeCoordinates_surfaceEnd_germ G C side anchor z hz hp
  have hchain := mfderiv_comp_apply (f := H) (g := F) z hF hH.mdifferentiableAt (e 0)
  rw [mfderiv_eq_fderiv] at hchain
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,Model 2)) (I' := sourceModel)
  rw [hd] at hchain
  have hcircle : ContMDiff 𝓘(ℝ,Model 2) (𝓡 1) ∞ (fun y : Model 2 => Circle.exp (y 0)) :=
    contMDiff_circleExp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contMDiff
  rw [mfderiv_prodMk ((hcircle z).mdifferentiableAt (by simp)) mdifferentiableAt_const] at hchain
  rw [mfderiv_const] at hchain
  change ((mfderiv 𝓘(ℝ,Model 2) (𝓡 1) (fun y : Model 2 => Circle.exp (y 0)) z) (e 0),
      (0 : N2)) = (mfderiv 𝓘(ℝ,Model 4) sourceModel F (H z))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (H z)).symm (fderiv ℝ H z (e 0))) at hchain
  exact hchain.symm

theorem actualNormalEndTubeCoordinates_surfaceEnd_normal_zero
    (C : AdaptedNormalChart G) (side : Bool) (anchor : actualNormalEndOpen G C side)
    (z : Model 2) (hz : 0 < z 1)
    (hp : Completion.surfaceMap d (surfaceEndParam d side z) ∈ C.chart.target) :
    let q := actualSurfaceEndChartCoordinates G C side z
    let v := fderiv ℝ (actualSurfaceEndChartCoordinates G C side) z (e 0)
    (mfderiv 𝓘(ℝ,Model 4) sourceModel (actualNormalEndTubeCoordinates G C side anchor) q
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm v)).2 = 0 :=
  congrArg Prod.snd (actualNormalEndTubeCoordinates_surfaceEnd_derivative G C side anchor z hz hp)

theorem actualNormalEndTubeCoordinates_surfaceEnd_longitude_one
    (C : AdaptedNormalChart G) (side : Bool) (anchor : actualNormalEndOpen G C side)
    (z : Model 2) (hz : 0 < z 1)
    (hp : Completion.surfaceMap d (surfaceEndParam d side z) ∈ C.chart.target) :
    let q := actualSurfaceEndChartCoordinates G C side z
    let v := fderiv ℝ (actualSurfaceEndChartCoordinates G C side) z (e 0)
    tubeLongitudeForm (actualNormalEndTubeCoordinates G C side anchor q).1
      (mfderiv 𝓘(ℝ,Model 4) sourceModel (actualNormalEndTubeCoordinates G C side anchor) q
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm v)).1 = 1 := by
  dsimp only
  rw [actualNormalEndTubeCoordinates_surfaceEnd_derivative G C side anchor z hz hp,
    actualNormalEndTubeCoordinates_surfaceEnd G C side anchor z hz hp]
  have h := circleNativeAngularForm_linear_exp
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z (e 0)
  change tubeLongitudeForm (Circle.exp (z 0))
    (mfderiv 𝓘(ℝ,Model 2) (𝓡 1) (fun y : Model 2 => Circle.exp (y 0)) z (e 0)) = (e 0) 0 at h
  simpa [EuclideanSpace.basisFun_apply] using h

theorem actualNormalChartTime_surfaceEnd
    (C : AdaptedNormalChart G) (side : Bool) (anchor : actualNormalEndOpen G C side)
    (z : Model 2) (hz : 0 < z 1)
    (hp : Completion.surfaceMap d (surfaceEndParam d side z) ∈ C.chart.target) :
    actualNormalChartTime G C (actualSurfaceEndChartCoordinates G C side z) = z 1 := by
  have h := actualNormalEndParameter_time G C side anchor
    (actualSurfaceEndChartCoordinates_mem_endDomain G C side z hz hp)
  rw [actualNormalEndParameter_surfaceEnd G C side anchor z hz hp] at h
  exact h.symm

theorem actualNormalChartTime_surfaceEnd_derivative_zero
    (C : AdaptedNormalChart G) (side : Bool) (anchor : actualNormalEndOpen G C side)
    (z : Model 2) (hz : 0 < z 1)
    (hp : Completion.surfaceMap d (surfaceEndParam d side z) ∈ C.chart.target) :
    fderiv ℝ (actualNormalChartTime G C) (actualSurfaceEndChartCoordinates G C side z)
      (fderiv ℝ (actualSurfaceEndChartCoordinates G C side) z (e 0)) = 0 := by
  let H := actualSurfaceEndChartCoordinates G C side
  have hH := (actualSurfaceEndChartCoordinates_contDiffAt G C side z hz hp).differentiableAt (by simp)
  have htime := actualNormalChartTime_surfaceEnd G C side anchor z hz hp
  have hT := (actualNormalChartTime_contDiffAt G C
    (actualSurfaceEndChartCoordinates_mem_endDomain G C side z hz hp).1
    (by rw [htime]; exact hz)).differentiableAt (by simp)
  have he : actualNormalChartTime G C ∘ H =ᶠ[𝓝 z] (fun y : Model 2 => y 1) := by
    filter_upwards [original_surfaceEnd_chart_eventually G C side z hz hp] with y hy
    exact actualNormalChartTime_surfaceEnd G C side anchor y hy.1 hy.2
  have hd : fderiv ℝ (actualNormalChartTime G C ∘ H) z =
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
    exact he.fderiv_eq.trans (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.fderiv
  rw [fderiv_comp z hT hH] at hd
  have hv := congrArg (fun L => L (e 0)) hd
  simpa [EuclideanSpace.basisFun_apply] using hv

theorem actualNormalEndDerivative_surfaceEnd_time_zero
    (C : AdaptedNormalChart G) (side : Bool) (anchor : actualNormalEndOpen G C side)
    (z : Model 2) (hz : 0 < z 1)
    (hp : Completion.surfaceMap d (surfaceEndParam d side z) ∈ C.chart.target) :
    (actualNormalEndDerivative G C side anchor (actualSurfaceEndChartCoordinates G C side z)
      (fderiv ℝ (actualSurfaceEndChartCoordinates G C side) z (e 0))).2 = 0 := by
  rw [actualNormalEndDerivative_snd G C side anchor
    (actualSurfaceEndChartCoordinates_mem_endDomain G C side z hz hp)]
  exact actualNormalChartTime_surfaceEnd_derivative_zero G C side anchor z hz hp

theorem actualNormalEndParameter_surfaceEnd_time_fderiv_zero
    (C : AdaptedNormalChart G) (side : Bool) (anchor : actualNormalEndOpen G C side)
    (z : Model 2) (hz : 0 < z 1)
    (hp : Completion.surfaceMap d (surfaceEndParam d side z) ∈ C.chart.target) :
    fderiv ℝ (fun y => (actualNormalEndParameter G C side anchor y).2.val)
      (actualSurfaceEndChartCoordinates G C side z)
      (fderiv ℝ (actualSurfaceEndChartCoordinates G C side) z (e 0)) = 0 := by
  have he : (fun y => (actualNormalEndParameter G C side anchor y).2.val) =ᶠ[
      𝓝 (actualSurfaceEndChartCoordinates G C side z)] actualNormalChartTime G C := by
    filter_upwards [(actualNormalEndDomain_isOpen G C side).mem_nhds
      (actualSurfaceEndChartCoordinates_mem_endDomain G C side z hz hp)] with y hy
    exact actualNormalEndParameter_time G C side anchor hy
  rw [he.fderiv_eq]
  exact actualNormalChartTime_surfaceEnd_derivative_zero G C side anchor z hz hp

#print axioms actualNormalEndParameter_surfaceEnd
#print axioms actualNormalEndTubeCoordinates_surfaceEnd_derivative
#print axioms actualNormalEndTubeCoordinates_surfaceEnd_normal_zero
#print axioms actualNormalEndTubeCoordinates_surfaceEnd_longitude_one
#print axioms actualNormalEndDerivative_surfaceEnd_time_zero
#print axioms actualNormalEndParameter_surfaceEnd_time_fderiv_zero

end KnotHolonomy.ContractRevision20261029.ActualSurfaceEndTubeDerivative
end
