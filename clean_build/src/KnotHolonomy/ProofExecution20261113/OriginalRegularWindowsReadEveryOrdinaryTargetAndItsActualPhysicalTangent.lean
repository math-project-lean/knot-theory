import KnotHolonomy.ProofExecution20261113.OriginalArbitraryOrdinaryTargetHasTheActualSmoothBranchAndTangentRows
import KnotHolonomy.ProofExecution20261113.OriginalASDEndOffAxisChartsGiveTheirActualTensorRecoding
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalWeakAdjointJetsTransferToTheirActualCover
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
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
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead actualAd unitaryFrame the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open ASDSectors (SU2Model)
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 26000000
set_option maxRecDepth 20000
open OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.GaugeGeometry
open OriginalArbitraryOrdinaryTargetHasTheActualSmoothBranchAndTangentRows
set_option maxHeartbeats 32000000

namespace KnotHolonomy.ProofExecution20261113.OriginalRegularWindowsReadEveryOrdinaryTargetAndItsActualPhysicalTangent

universe u

private abbrev Z := Model 4

private theorem local_inverses_agree {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {e f : OpenPartialHomeomorph P Q} {x : P}
    (he : x ∈ e.source) (hf : x ∈ f.source) (h : (e : P → Q) =ᶠ[𝓝 x] f) :
    (e.symm : Q → P) =ᶠ[𝓝 (e x)] f.symm := by
  have het := e.map_source he
  have hec : ContinuousAt e.symm (e x) := e.symm.continuousAt het
  have he' : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [ContinuousAt,e.left_inv he] using hec
  have hnear := he'.eventually (Filter.Eventually.and (f.open_source.mem_nhds hf) h)
  filter_upwards [hnear,e.open_target.mem_nhds het] with y hy hyt
  calc
    e.symm y = f.symm (f (e.symm y)) := (f.left_inv hy.1).symm
    _ = f.symm y := congrArg f.symm (hy.2.symm.trans (e.right_inv hyt))

private theorem actual_cover_chart_smooth {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) {ν : ℕ} (hν : ν ≠ 0) (C : ASDGeometry.AdaptedNormalChart G)
    (U : Set Z) (hU : IsOpen U) (hUeq : U = ASDAdjoint.OffAxisSource (G := G) ν C)
    (f : OpenPartialHomeomorph Z (ASDGeometry.Complement G))
    (hf : ∀ w : ASDAdjoint.OffAxisSource (G := G) ν C, w.val ∈ f.source →
      f w.val = ASDAdjoint.coverPoint ν C w) :
    ∀ z ∈ f.source ∩ U, ContMDiffAt 𝓘(ℝ,Z) (𝓡 4) ∞ f z ∧
      ContMDiffAt (𝓡 4) 𝓘(ℝ,Z) ∞ f.symm (f z) := by
  intro z hz
  let w : ASDAdjoint.OffAxisSource (G := G) ν C := ⟨z,hUeq ▸ hz.2⟩
  obtain ⟨g,hg,hVal,hgFor,hgInv⟩ :=
    original_complement_uniformizing_map_smooth_local_inverse G hν C w
  have hGerm : (f : Z → ASDGeometry.Complement G) =ᶠ[𝓝 z] g := by
    filter_upwards [f.open_source.mem_nhds hz.1,g.open_source.mem_nhds hg,
      hU.mem_nhds hz.2] with x hf' hg' hx
    let w' : ASDAdjoint.OffAxisSource (G := G) ν C := ⟨x,hUeq ▸ hx⟩
    exact (hf w' hf').trans (hVal w' hg').symm
  have hInvGerm := local_inverses_agree hz.1 hg hGerm
  have hq : f z = ASDAdjoint.coverPoint ν C w := hf w hz.1
  rw [← hq] at hgInv
  exact ⟨hgFor.congr_of_eventuallyEq hGerm,hgInv.congr_of_eventuallyEq hInvGerm⟩

private def ordinaryChart {M : Type*} [TopologicalSpace M] [ChartedSpace Z M]
    (q : M) : OpenPartialHomeomorph M Z where
  toPartialEquiv := extChartAt (𝓡 4) q
  open_source := isOpen_extChartAt_source q
  open_target := isOpen_extChartAt_target q
  continuousOn_toFun := continuousOn_extChartAt q
  continuousOn_invFun := continuousOn_extChartAt_symm q


theorem the_same_fixed_ordinary_target_admits_both_the_original_ordinary_and_the_off_axis_physical_changes :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let e := S4StereographicMetric.basis
    ∀ (a : P) (B : Set (Model 4)),
      let χ := extChartAt (𝓡 4) a
      let jac := fun (F : OpenPartialHomeomorph (Model 4) (Model 4))
        (z : Model 4) (i j : Fin 4) => (fderiv ℝ (fun w => F w) z (e i)).ofLp j
      IsOpen B →
      (∀ (b : P) (W : Set (Model 4)) (z₀ : Model 4),
        let ψ := extChartAt (𝓡 4) b
        IsOpen W → z₀ ∈ W → z₀ ∈ ψ.target → ψ.symm z₀ ∈ χ.source → χ (ψ.symm z₀) ∈ B →
        ∃ F : OpenPartialHomeomorph (Model 4) (Model 4),
          z₀ ∈ F.source ∧ F.source ⊆ ψ.target ∩ W ∧ F.target ⊆ χ.target ∩ B ∧
          ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
          ∀ z ∈ F.source,
            χ.symm (F z) = ψ.symm z ∧ F z = χ (ψ.symm z) ∧
            ∀ i, (chartFrame b z i : Model 4) =
              ∑ j : Fin 4, jac F z i j • (chartFrame a (F z) j : Model 4)) ∧
      ∀ (s : Completion.Surface disk) (W : Set (Model 4)),
        let C := S.atlas.charts s
        let D := ASDAdjoint.OffAxisSource (G := G) ν C.chart
        let p := ASDAdjoint.coverPoint ν C.chart
        ∀ z₀ : ↥D, IsOpen W → z₀.val ∈ W → p z₀ ∈ χ.source → χ (p z₀) ∈ B →
        ∃ F : OpenPartialHomeomorph (Model 4) (Model 4),
          z₀.val ∈ F.source ∧ F.source ⊆ D ∩ W ∧ F.target ⊆ χ.target ∩ B ∧
          ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
          ∀ z : ↥D, z.val ∈ F.source →
            χ.symm (F z.val) = p z ∧ F z.val = χ (p z) ∧
            ∀ i, (ASDAdjoint.coverTangent ν C.chart z (e i) : Model 4) =
              ∑ j : Fin 4, jac F z.val i j • (chartFrame a (F z.val) j : Model 4) := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P e a B χ jac hB
  constructor
  · intro b W z₀ ψ hW hzW hzψ hzχ hzB
    let f := (ordinaryChart b).symm
    have hf (z : Model 4) (hz : z ∈ f.source ∩ W) :
        ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ f z ∧
        ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ f.symm (f z) := by
      have htarget : z ∈ ψ.target := hz.1
      have hsource : f z ∈ ψ.source := ψ.map_target htarget
      constructor
      · exact (contMDiffOn_extChartAt_symm b).contMDiffAt
          ((isOpen_extChartAt_target b).mem_nhds htarget)
      · exact contMDiffAt_extChartAt' (by
          rw [← extChartAt_source (𝓡 4) b]
          exact hsource)
    obtain ⟨F, hz₀, hsource, htarget, hfor, _, hF, hFi, hrows⟩ :=
      a_regular_source_has_the_full_branch_to_any_overlapping_ordinary_window_with_all_actual_tangent_rows
        f a W B z₀ hW hB hzψ hzW hzχ hzB hf
    have hs : F.source ⊆ ψ.target ∩ W := by
      intro z hz
      rw [hsource] at hz
      exact hz.1
    refine ⟨F, hz₀, hs, htarget, hF, hFi, ?_⟩
    intro z hz
    obtain ⟨hpoint, _, hrow⟩ := hrows z hz
    refine ⟨hpoint, hfor z, ?_⟩
    intro i
    simp only [chartFrame, EuclideanSpace.basisFun_apply]
    exact hrow i
  · intro s W C D p z₀ hW hzW hzχ hzB
    have hν : ν ≠ 0 := Nat.ne_of_gt C.positive_order
    obtain ⟨f, hf₀, hval, _, _⟩ :=
      original_complement_uniformizing_map_smooth_local_inverse G hν C.chart z₀
    have hD : IsOpen D := C.offAxis_open
    have hsmooth := actual_cover_chart_smooth G hν C.chart D hD rfl f hval
    have hf (z : Model 4) (hz : z ∈ f.source ∩ (D ∩ W)) :
        ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ f z ∧
        ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ f.symm (f z) :=
      hsmooth z ⟨hz.1, hz.2.1⟩
    have hstart : f z₀.val = p z₀ := hval z₀ hf₀
    have hstartχ : f z₀.val ∈ χ.source := by
      rw [hstart]
      exact hzχ
    have hstartB : χ (f z₀.val) ∈ B := by
      rw [hstart]
      exact hzB
    obtain ⟨F, hz₀, hsource, htarget, hfor, _, hF, hFi, hrows⟩ :=
      a_regular_source_has_the_full_branch_to_any_overlapping_ordinary_window_with_all_actual_tangent_rows
        f a (D ∩ W) B z₀.val (hD.inter hW) hB hf₀ ⟨z₀.property, hzW⟩ hstartχ hstartB hf
    have hs (z : Model 4) (hz : z ∈ F.source) : z ∈ f.source ∩ (D ∩ W) := by
      rw [hsource] at hz
      exact hz.1
    refine ⟨F, hz₀, fun z hz => (hs z hz).2, htarget, hF, hFi, ?_⟩
    intro z hz
    obtain ⟨hpoint, _, hrow⟩ := hrows z.val hz
    have hp : f z.val = p z := hval z (hs z.val hz).1
    refine ⟨hpoint.trans hp, (hfor z.val).trans (congrArg χ hp), ?_⟩
    have hgerm : (Subtype.val ∘ (f : Model 4 → P) : Model 4 → Completion.Ambient disk)
        =ᶠ[𝓝 z.val] ASDGeometry.uniformizingMap G ν C.chart := by
      filter_upwards [F.open_source.mem_nhds hz] with w hw
      have hsw := hs w hw
      exact congrArg Subtype.val (hval ⟨w, hsw.2.1⟩ hsw.1)
    have hd := (hf z.val (hs z.val hz)).1
    intro i
    have ht := original_complement_cover_mfderiv_eq_native_coverTangent
      G ν C.chart z f hd hgerm (e i)
    simp only [chartFrame, EuclideanSpace.basisFun_apply]
    exact ht.symm.trans (hrow i)

end KnotHolonomy.ProofExecution20261113.OriginalRegularWindowsReadEveryOrdinaryTargetAndItsActualPhysicalTangent
