import KnotHolonomy.ProofExecution20261113.OriginalSeamProjectionFixesExactlyItsOwnSurfaceAxis
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
open OriginalOneTwoEndBoundaryKeepsItsLiteralNativeCollarsAndCubicLattice
open KnotHolonomy.Family KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open KnotHolonomy.ProofExecution20261113.OriginalFiniteChartFluxReadsItsActualOrientedTransitions
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes

open OriginalOneCollaredBaselineHasItsSignedIntrinsicSurfaceFlux
open OriginalSameBaselinePullsBackOnItsActualSeamTubes

open KnotHolonomy.ProofExecution20261113.OriginalSameBaselineHasItsActualOrientedNativeEndCorrection
open KnotHolonomy.ProofExecution20261113.OriginalSameSeamTubeCovectorRetainsItsPhysicalAngularCorrection
local notation "G₀" => CompletionGeometryAssembly.geometryData

local notation "IS" => 𝓡 2
local notation "IA" => 𝓡 4
local notation "IT" => sourceModel.prod 𝓘(ℝ, ℝ)
local notation "IE" => Completion.surfaceEndModel
local notation "seam" => CompletionNormalMetricSeam.seamSurface

open KnotHolonomy.ProofExecution20261113.OriginalSameSignedSurfaceFluxHasItsOrientedEndCorrection
open KnotHolonomy.ProofExecution20261113.OriginalSameBaselineMatchesBothEntireEnds
open KnotHolonomy.ProofExecution20261113.OriginalWholeEndFormIsHorizontalOnOpenSeamNeighborhoods
open KnotHolonomy.ProofExecution20261113.OriginalSeamSupportedSurfaceFormKeepsTheSameSignedFlux

namespace KnotHolonomy.ProofExecution20261113.OriginalSeamParametersCarryTheirOrderedNormalDisk

-- Use the same signed time in both charts. The order in the model of
-- the surface is longitude, time. The order in the model of the tube
-- is longitude, time, normal-real, normal-imaginary.
private def surfaceSplit : Model 2 ≃L[ℝ] Model 1 × ℝ := by
  let L : Model 2 ≃ₗ[ℝ] Model 1 × ℝ :=
    { toFun := fun y => (WithLp.toLp 2 ![y 0],y 1)
      invFun := fun q => WithLp.toLp 2 ![q.1 0,q.2]
      left_inv := by
        intro y
        ext i
        fin_cases i <;> rfl
      right_inv := by
        intro q
        apply Prod.ext
        · ext i
          fin_cases i
          rfl
        · rfl
      map_add' := by
        intro y w
        apply Prod.ext
        · ext i
          fin_cases i
          rfl
        · rfl
      map_smul' := by
        intro c y
        apply Prod.ext
        · ext i
          fin_cases i
          rfl
        · rfl }
  exact L.toContinuousLinearEquiv

private def surfaceSplitChart :
    PartialDiffeomorph 𝓘(ℝ, Model 2) IE (Model 2) (Model 1 × ℝ) ∞ where
  __ := surfaceSplit.toHomeomorph.toOpenPartialHomeomorph
  contMDiffOn_toFun := by
    have ha : ContMDiff 𝓘(ℝ, Model 2) (𝓡 1) ∞
        (fun y => (surfaceSplit y).1) :=
      (contDiff_fst.comp surfaceSplit.contDiff).contMDiff
    have hb : ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞
        (fun y => (surfaceSplit y).2) :=
      (contDiff_snd.comp surfaceSplit.contDiff).contMDiff
    exact (ha.prodMk hb).contMDiffOn
  contMDiffOn_invFun := by
    have ha : ContMDiff IE (𝓡 1) ∞ (fun q : Model 1 × ℝ => q.1) := contMDiff_fst
    have hb : ContMDiff IE 𝓘(ℝ, ℝ) ∞ (fun q : Model 1 × ℝ => q.2) := contMDiff_snd
    exact (surfaceSplit.symm.contDiff.contMDiff.comp (ha.prodMk_space hb)).contMDiffOn

-- Use the actual chart on the open seam time, including its core side.
-- The two product factors are checked with their respective models.
private def parameterInverse {K : Representative} (d : ImmersedDisk K)
    (t : Circle × Completion.SeamTime d) :
    PartialDiffeomorph IE IE (Model 1 × ℝ) (Circle × Completion.SeamTime d) ∞ where
  __ := (chartAt (ModelProd (Model 1) ℝ) t).symm
  contMDiffOn_toFun := by
    have ha : ContMDiffOn (𝓡 1) (𝓡 1) ∞
        (chartAt (Model 1) t.1).symm (chartAt (Model 1) t.1).target :=
      contMDiffOn_chart_symm
    have hb : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (chartAt ℝ t.2).symm (chartAt ℝ t.2).target := contMDiffOn_chart_symm
    exact ha.prodMap hb
  contMDiffOn_invFun := by
    have ha : ContMDiffOn (𝓡 1) (𝓡 1) ∞
        (chartAt (Model 1) t.1) (chartAt (Model 1) t.1).source := contMDiffOn_chart
    have hb : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (chartAt ℝ t.2) (chartAt ℝ t.2).source := contMDiffOn_chart
    exact ha.prodMap hb

private def parameterChart {K : Representative} (d : ImmersedDisk K)
    (t : Circle × Completion.SeamTime d) :
    PartialDiffeomorph 𝓘(ℝ, Model 2) IE (Model 2) (Circle × Completion.SeamTime d) ∞ :=
  surfaceSplitChart.trans (parameterInverse d t)

private theorem parameterCentre {K : Representative} (d : ImmersedDisk K)
    (t : Circle × Completion.SeamTime d) :
    ∃ x ∈ (parameterChart d t).source, parameterChart d t x = t := by
  let c := chartAt (ModelProd (Model 1) ℝ) t
  have ht : t ∈ c.source := mem_chart_source _ _
  let x := surfaceSplit.symm (c t)
  have hx : surfaceSplit x = c t := surfaceSplit.apply_symm_apply _
  refine ⟨x,?_,?_⟩
  · change x ∈ (univ : Set (Model 2)) ∧ surfaceSplit x ∈ c.target
    exact ⟨mem_univ _,by rw [hx]; exact c.map_source ht⟩
  · change c.symm (surfaceSplit x) = t
    rw [hx, c.left_inv ht]

private theorem base_value (z : Model 4) :
    ASDGeometry.baseCoordinates z = WithLp.toLp 2 ![z 0,z 1] := by
  ext i
  fin_cases i <;>
    norm_num [ASDGeometry.baseCoordinates, EuclideanSpace.basisFun_apply, PiLp.single_apply]

private def blockSplit : Model 4 ≃L[ℝ] Model 2 × Model 2 := by
  let L : Model 4 ≃ₗ[ℝ] Model 2 × Model 2 :=
    { toFun := fun z => (WithLp.toLp 2 ![z 0,z 1],WithLp.toLp 2 ![z 2,z 3])
      invFun := fun q => WithLp.toLp 2 ![q.1 0,q.1 1,q.2 0,q.2 1]
      left_inv := by
        intro z
        ext i
        fin_cases i <;> rfl
      right_inv := by
        intro q
        apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
      map_add' := by
        intro z w
        apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
      map_smul' := by
        intro c z
        apply Prod.ext <;> ext i <;> fin_cases i <;> rfl }
  exact L.toContinuousLinearEquiv

private def blockChart : PartialDiffeomorph 𝓘(ℝ, Model 4)
    (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) (Model 4) (Model 2 × Model 2) ∞ where
  __ := blockSplit.toHomeomorph.toOpenPartialHomeomorph
  contMDiffOn_toFun := by
    have ha : ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 2) ∞
        (fun z => (blockSplit z).1) :=
      (contDiff_fst.comp blockSplit.contDiff).contMDiff
    have hb : ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 2) ∞
        (fun z => (blockSplit z).2) :=
      (contDiff_snd.comp blockSplit.contDiff).contMDiff
    exact (ha.prodMk hb).contMDiffOn
  contMDiffOn_invFun := by
    have ha : ContMDiff (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) 𝓘(ℝ, Model 2) ∞
        (fun q : Model 2 × Model 2 => q.1) := contMDiff_fst
    have hb : ContMDiff (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) 𝓘(ℝ, Model 2) ∞
        (fun q : Model 2 × Model 2 => q.2) := contMDiff_snd
    exact (blockSplit.symm.contDiff.contMDiff.comp (ha.prodMk_space hb)).contMDiffOn

-- Carry the full normal plane through the surface chart before imposing
-- the physical radius of the tubular map.
private def parameterWithDisk {K : Representative} (d : ImmersedDisk K)
    (h : PartialDiffeomorph 𝓘(ℝ, Model 2) IE (Model 2) (Circle × Completion.SeamTime d) ∞) :
    PartialDiffeomorph (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
      (Model 2 × Model 2) ((Circle × Completion.SeamTime d) × Model 2) ∞ where
  __ := h.toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl (Model 2))
  contMDiffOn_toFun := h.contMDiffOn_toFun.prodMap contMDiff_id.contMDiffOn
  contMDiffOn_invFun := h.contMDiffOn_invFun.prodMap contMDiff_id.contMDiffOn

private def moveTimeLast {K : Representative} (d : ImmersedDisk K) :
    Diffeomorph (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) IT
      ((Circle × Completion.SeamTime d) × Model 2) (Source × Completion.SeamTime d) ∞ where
  toEquiv :=
    { toFun := fun q => ((q.1.1,q.2),q.1.2)
      invFun := fun q => ((q.1.1,q.2),q.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  contMDiff_toFun :=
    ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk
      (contMDiff_snd.comp contMDiff_fst)
  contMDiff_invFun :=
    ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk
      (contMDiff_snd.comp contMDiff_fst)

private def orderedChart {K : Representative} (d : ImmersedDisk K)
    (h : PartialDiffeomorph 𝓘(ℝ, Model 2) IE (Model 2) (Circle × Completion.SeamTime d) ∞) :
    PartialDiffeomorph 𝓘(ℝ, Model 4) IT (Model 4) (Source × Completion.SeamTime d) ∞ :=
  (blockChart.trans (parameterWithDisk d h)).trans (moveTimeLast d).toPartialDiffeomorph

private theorem orderedChart_source {K : Representative} (d : ImmersedDisk K)
    (h : PartialDiffeomorph 𝓘(ℝ, Model 2) IE (Model 2) (Circle × Completion.SeamTime d) ∞)
    (z : Model 4) :
    z ∈ (orderedChart d h).source ↔ ASDGeometry.baseCoordinates z ∈ h.source := by
  rw [base_value]
  change ((z ∈ (univ : Set (Model 4)) ∧
    ((blockSplit z).1 ∈ h.source ∧ (blockSplit z).2 ∈ (univ : Set (Model 2)))) ∧
    parameterWithDisk d h (blockSplit z) ∈ (univ : Set ((Circle × Completion.SeamTime d) × Model 2))) ↔ _
  exact ⟨fun hz => hz.1.2.1, fun hz => ⟨⟨mem_univ _,hz,mem_univ _⟩,mem_univ _⟩⟩

private theorem orderedChart_value {K : Representative} (d : ImmersedDisk K)
    (h : PartialDiffeomorph 𝓘(ℝ, Model 2) IE (Model 2) (Circle × Completion.SeamTime d) ∞)
    (z : Model 4) :
    orderedChart d h z = (((h (ASDGeometry.baseCoordinates z)).1,WithLp.toLp 2 ![z 2,z 3]),
      (h (ASDGeometry.baseCoordinates z)).2) := by
  rw [base_value]
  rfl

private theorem block_base (y u : Model 2) :
    ASDGeometry.baseCoordinates (WithLp.toLp 2 ![y 0,y 1,u 0,u 1]) = y := by
  rw [base_value]
  ext i
  fin_cases i <;> rfl

private theorem orderedChart_block {K : Representative} (d : ImmersedDisk K)
    (h : PartialDiffeomorph 𝓘(ℝ, Model 2) IE (Model 2) (Circle × Completion.SeamTime d) ∞)
    (y u : Model 2) (hy : y ∈ h.source) :
    let z : Model 4 := WithLp.toLp 2 ![y 0,y 1,u 0,u 1]
    let q : Source × Completion.SeamTime d := (((h y).1,u),(h y).2)
    z ∈ (orderedChart d h).source ∧ orderedChart d h z = q ∧
      q ∈ (orderedChart d h).target ∧ (orderedChart d h).symm q = z := by
  let z : Model 4 := WithLp.toLp 2 ![y 0,y 1,u 0,u 1]
  have hz : z ∈ (orderedChart d h).source :=
    (orderedChart_source d h z).2 (by rw [show ASDGeometry.baseCoordinates z = y from block_base y u]; exact hy)
  have hu : (WithLp.toLp 2 ![z 2,z 3] : Model 2) = u := by
    ext i
    fin_cases i <;> rfl
  have hq : orderedChart d h z = (((h y).1,u),(h y).2) := by
    rw [orderedChart_value,show ASDGeometry.baseCoordinates z = y from block_base y u,hu]
  refine ⟨hz,hq,?_,?_⟩
  · simpa only [hq] using (orderedChart d h).map_source hz
  · have hl : (orderedChart d h).symm (orderedChart d h z) = z :=
      (orderedChart d h).left_inv hz
    rw [hq] at hl
    exact hl

/-- Simultaneous local parametrizations of the seam and the source of
its physical tube. The normal disk has its original two coordinates,
with the inverse formula on each entire fiber of the parameter chart. -/
theorem the_seam_parameters_carry_their_ordered_normal_disk :
∀ {K : Representative} (d : ImmersedDisk K) (e : Bool) (t : Circle × Completion.SeamTime d),
    ∃ (h : PartialDiffeomorph 𝓘(ℝ, Model 2) IE (Model 2) (Circle × Completion.SeamTime d) ∞)
      (H : PartialDiffeomorph 𝓘(ℝ, Model 4) IT (Model 4) (Source × Completion.SeamTime d) ∞)
      (x : Model 2) (z₀ : Model 4),
      x ∈ h.source ∧ h x = t ∧ z₀ = WithLp.toLp 2 ![x 0,x 1,0,0] ∧
      ASDGeometry.baseCoordinates z₀ = x ∧ z₀ ∈ H.source ∧
      H z₀ = ((t.1,0),t.2) ∧ ‖(H z₀).1.2‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) ∧
      (∀ y, h y = (chartAt (ModelProd (Model 1) ℝ) t).symm (WithLp.toLp 2 ![y 0],y 1)) ∧
      (∀ z, z ∈ H.source ↔ ASDGeometry.baseCoordinates z ∈ h.source) ∧
      (∀ z, H z = (((h (ASDGeometry.baseCoordinates z)).1,WithLp.toLp 2 ![z 2,z 3]),
        (h (ASDGeometry.baseCoordinates z)).2)) ∧
      ∀ y ∈ h.source, ∀ u : Model 2,
        let z : Model 4 := WithLp.toLp 2 ![y 0,y 1,u 0,u 1]
        let q : Source × Completion.SeamTime d := (((h y).1,u),(h y).2)
        ASDGeometry.baseCoordinates z = y ∧ z ∈ H.source ∧ H z = q ∧
          q ∈ H.target ∧ H.symm q = z := by
  intro K d e t
  let h := parameterChart d t
  let H := orderedChart d h
  obtain ⟨x,hx,ht⟩ := parameterCentre d t
  let z₀ : Model 4 := WithLp.toLp 2 ![x 0,x 1,0,0]
  have hz : z₀ ∈ H.source := (orderedChart_block d h x 0 hx).1
  have hv : H z₀ = ((t.1,0),t.2) := by
    have htx : h x = t := ht
    exact (orderedChart_block d h x 0 hx).2.1.trans (by rw [htx])
  refine ⟨h,H,x,z₀,hx,ht,rfl,block_base x 0,hz,hv,?_,fun _ => rfl,
    orderedChart_source d h,orderedChart_value d h,?_⟩
  · rw [hv]
    exact (show ‖(0 : Model 2)‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) by
      rw [norm_zero]
      exact tubeRadius_pos _)
  · intro y hy u
    exact ⟨block_base y u,orderedChart_block d h y u hy⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (e : Bool) (t : Circle × Completion.SeamTime d),
    ∃ (h : PartialDiffeomorph 𝓘(ℝ, Model 2) IE (Model 2) (Circle × Completion.SeamTime d) ∞)
      (H : PartialDiffeomorph 𝓘(ℝ, Model 4) IT (Model 4) (Source × Completion.SeamTime d) ∞)
      (x : Model 2) (z₀ : Model 4),
      x ∈ h.source ∧ h x = t ∧ z₀ = WithLp.toLp 2 ![x 0,x 1,0,0] ∧
      ASDGeometry.baseCoordinates z₀ = x ∧ z₀ ∈ H.source ∧
      H z₀ = ((t.1,0),t.2) ∧ ‖(H z₀).1.2‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) ∧
      (∀ y, h y = (chartAt (ModelProd (Model 1) ℝ) t).symm (WithLp.toLp 2 ![y 0],y 1)) ∧
      (∀ z, z ∈ H.source ↔ ASDGeometry.baseCoordinates z ∈ h.source) ∧
      (∀ z, H z = (((h (ASDGeometry.baseCoordinates z)).1,WithLp.toLp 2 ![z 2,z 3]),
        (h (ASDGeometry.baseCoordinates z)).2)) ∧
      ∀ y ∈ h.source, ∀ u : Model 2,
        let z : Model 4 := WithLp.toLp 2 ![y 0,y 1,u 0,u 1]
        let q : Source × Completion.SeamTime d := (((h y).1,u),(h y).2)
        ASDGeometry.baseCoordinates z = y ∧ z ∈ H.source ∧ H z = q ∧
          q ∈ H.target ∧ H.symm q = z := the_seam_parameters_carry_their_ordered_normal_disk

end KnotHolonomy.ProofExecution20261113.OriginalSeamParametersCarryTheirOrderedNormalDisk
