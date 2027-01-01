import CT01ActualSmoothChartOverlap
import CT01ActualPlaneMarkTransport
import CT01IntegralPhysicalChartShiftReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 1024
open Set Function CategoryTheory DifferentialGeometry.Topology Metric Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualSmoothOrientationSection
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualTwoCapGluing001 SourceOpenCollarGluing GP031044Record GP031045V2 GP031050
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open CT01ActualOrientationSection CT01ActualOrientationChartSeed CT01ActualSmoothChartSign
open CT01ActualSmoothChartOverlap CT01ActualPlaneCubeMark CT01ActualPlaneMarkTransport
open CT01IntegralPhysicalChartCompatibility
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "Y" => OriginalSigma x d G
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem nativeChartShift_comp_two {M : Type} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [FiniteDimensional ℝ M] (p q c : M) :
    (nativeChartShift 2 q c).comp (nativeChartShift 2 p q) = nativeChartShift 2 p c := by
  unfold nativeChartShift
  rw [←integralRelativeHomologyMap_comp]
  let i : C(M,M) := (Homeomorph.addRight (q-p) : M ≃ₜ M)
  let j : C(M,M) := (Homeomorph.addRight (c-q) : M ≃ₜ M)
  let k : C(M,M) := (Homeomorph.addRight (c-p) : M ≃ₜ M)
  have h : j.comp i = k := by
    apply ContinuousMap.ext
    intro z
    change (z+(q-p))+(c-q) = z+(c-p)
    abel
  have go {f g : C(M,M)} (hf : MapsTo f ({p}:Set M)ᶜ ({c}:Set M)ᶜ)
      (hg : MapsTo g ({p}:Set M)ᶜ ({c}:Set M)ᶜ) (he : f=g) :
      integralRelativeHomologyMap 2 f hf = integralRelativeHomologyMap 2 g hg := by
    subst g
    rfl
  exact go _ _ h

section MarkReadback
variable {X M : Type} [TopologicalSpace X] [T1Space X]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]

def pointMarkInChart (μ : integralLocalHomology 2 (0:M))
    (e : OpenPartialHomeomorph X M) (p : X) (h : p ∈ e.source) :
    integralLocalHomology 2 p :=
  (physicalChartToZeroEquiv 2 e p h).symm μ

theorem pointMarkInChart_readBack (μ : integralLocalHomology 2 (0:M))
    (e : OpenPartialHomeomorph X M) (p : X) (h : p ∈ e.source) :
    physicalChartToZero 2 e p h (pointMarkInChart μ e p h) = μ :=
  (physicalChartToZeroEquiv 2 e p h).apply_symm_apply μ
theorem uniform_chart_point_markings_generic
    (μ : integralLocalHomology 2 (0:M)) (a : X → OpenPartialHomeomorph X M)
    (ha : ∀ p : X, p ∈ (a p).source) (dM : Module.finrank ℝ M = 1+1)
    (good : ∀ p : X, ∃ (e : OpenPartialHomeomorph X M) (U : Set X), IsOpen U ∧ p ∈ U ∧ U ⊆ e.source ∧
      ∀ q ∈ U,
        DifferentiableAt ℝ (CT01ActualSmoothChartOverlap.actualRelativeChartOverlap e (a q)) (e q) ∧
        0 < (fderiv ℝ (CT01ActualSmoothChartOverlap.actualRelativeChartOverlap e (a q)) (e q)).det)
    (p : X) :
      ∃ (e : OpenPartialHomeomorph X M) (c : M) (r : ℝ), 0 < r ∧
      closedBall c r ⊆ e.target ∧ ∃ (W : Set X), IsOpen W ∧ p ∈ W ∧
      W ⊆ e.symm '' closedBall c r ∧ ∃ ζ : integralLocalHomology 2 c,
      ∀ (q : X) (_ : q ∈ W) (he : q ∈ e.source),
        nativeChartShift 2 (e q) c ((integralLocalHomologyOpenPartialHomeomorphIso 2 e q he).hom.hom
          (pointMarkInChart μ (a q) q (ha q))) = ζ := by
  obtain ⟨e,U,op,hp,inc,hs⟩ := good p
  let c := e p
  let V := e.target ∩ e.symm ⁻¹' U
  have oV : IsOpen V := e.symm.continuousOn.isOpen_inter_preimage e.open_target op
  have cV : c ∈ V := ⟨e.map_source (inc hp),by
    change e.symm (e p) ∈ U
    rwa [e.left_inv (inc hp)]⟩
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp oV c cV
  let s := r/2
  have sr : s < r := by dsimp [s]; linarith
  have sp : 0 < s := by dsimp [s]; linarith
  have hB : closedBall c s ⊆ V := fun _ hz =>
    sub (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt sr))
  let W := e.source ∩ e ⁻¹' ball c s
  have oW : IsOpen W := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  have pW : p ∈ W := ⟨inc hp,mem_ball_self sp⟩
  refine ⟨e,c,s,sp,fun _ hz => (hB hz).1,W,oW,pW,?_,nativeChartShift 2 (0:M) c μ,?_⟩
  · intro q hq
    exact ⟨e q,ball_subset_closedBall hq.2,e.left_inv hq.1⟩
  · intro q hq he
    have qU : q ∈ U := by
      have h := (hB (ball_subset_closedBall hq.2)).2
      change e.symm (e q) ∈ U at h
      rwa [e.left_inv he] at h
    have h := hs q qU
    have same := physicalChartToZero_positive_overlap e (a q) q he
      (ha q) h.1 h.2 1 dM
    have seed : physicalChartToZero 2 e q he (pointMarkInChart μ (a q) q (ha q)) = μ := by
      exact (DFunLike.congr_fun same (pointMarkInChart μ (a q) q (ha q))).trans
        (pointMarkInChart_readBack μ (a q) q (ha q))
    have mark := (physicalChartToZero_readback_nativeChartShift 2 e q he (pointMarkInChart μ (a q) q (ha q))).symm.trans seed
    have comp := DFunLike.congr_fun (nativeChartShift_comp_two (e q) 0 c)
      ((integralLocalHomologyOpenPartialHomeomorphIso 2 e q he).hom.hom (pointMarkInChart μ (a q) q (ha q)))
    exact comp.symm.trans (congrArg (nativeChartShift 2 (0:M) c) mark)


end MarkReadback

section Charted
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold (𝓡 2) ∞ X]

/-- The integral precursor of the original rational target: the inverse of the
actual O-corrected point chart pulls back the exact original positive cube. -/
def literalSmoothPointMark (O : SmoothOrientation (n:=2) X) (p : X) :
    integralLocalHomology 2 p :=
  pointMarkInChart literalPlaneTwo (surfacePointChart O p) p (surfacePointChart_source O p)

theorem literalSmoothPointMark_localUniform
    (O : SmoothOrientation (n:=2) X) (p : X) :
      ∃ (e : OpenPartialHomeomorph X E) (c : E) (r : ℝ), 0 < r ∧
      closedBall c r ⊆ e.target ∧ ∃ (W : Set X), IsOpen W ∧ p ∈ W ∧
      W ⊆ e.symm '' closedBall c r ∧ ∃ ζ : integralLocalHomology 2 c,
      ∀ (q : X) (_ : q ∈ W) (he : q ∈ e.source),
        chartShift (e q) c ((integralLocalHomologyOpenPartialHomeomorphIso 2 e q he).hom.hom
          (literalSmoothPointMark O q)) = ζ := by
  exact uniform_chart_point_markings_generic literalPlaneTwo (surfacePointChart O)
    (surfacePointChart_source O) (by simp) (uniformPositiveSurfaceWindow O) p

end Charted

/-- For supplied actual O, the literal original positive point marks fit a
common chart-ball-supported integral class, and therefore the r383 receiver.
The theorem does not assume or construct a preexisting absolute normalizer. -/
theorem literal_original_smooth_point_marks_locally_supported (P : GP01Data x d G) :
    letI := originalSigmaChartedSpace x d G
    letI := GP031052.originalSigmaIsManifold x d G P
    letI := GP031054.originalSigmaHausdorff x d G
    ∀ O : SmoothOrientation (n:=2) Y,
      ActualOrientationSectionLocallySupported x d G (literalSmoothPointMark O) := by
  let := originalSigmaChartedSpace x d G
  let := GP031052.originalSigmaIsManifold x d G P
  let := GP031054.originalSigmaHausdorff x d G
  intro O
  exact uniform_chart_markings_give_original_locally_supported_section x d G
    (literalSmoothPointMark O) (literalSmoothPointMark_localUniform O)
theorem literal_original_absolute_agreement_at_all_points (P : GP01Data x d G)
    [PreconnectedSpace Y] :
    letI := originalSigmaChartedSpace x d G
    letI := GP031052.originalSigmaIsManifold x d G P
    letI := GP031054.originalSigmaHausdorff x d G
    ∀ (O : SmoothOrientation (n:=2) Y) (Z : integralSingularHomology 2 Y) (q : Y),
      integralAbsoluteToRelative 2 ({q}:Set Y)ᶜ Z = literalSmoothPointMark O q →
      ∀ p : Y, integralAbsoluteToRelative 2 ({p}:Set Y)ᶜ Z = literalSmoothPointMark O p := by
  let := originalSigmaChartedSpace x d G
  let := GP031052.originalSigmaIsManifold x d G P
  let := GP031054.originalSigmaHausdorff x d G
  intro O Z q hq p
  exact actual_orientation_agreement_everywhere x d G Z
    (literalSmoothPointMark O) (literal_original_smooth_point_marks_locally_supported x d G P O) q hq p

#print axioms literal_original_absolute_agreement_at_all_points
#print axioms uniform_chart_point_markings_generic
#print axioms literalSmoothPointMark_localUniform
#print axioms pointMarkInChart_readBack
#print axioms literal_original_smooth_point_marks_locally_supported
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualSmoothOrientationSection
