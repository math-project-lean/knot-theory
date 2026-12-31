import KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
import KnotHolonomy.ProofExecution20261113.OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 21000
set_option maxHeartbeats 37000000
set_option synthInstance.maxHeartbeats 1500000
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall)
open OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference

open OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
set_option maxRecDepth 38000
set_option maxHeartbeats 98000000
open OriginalNativeCompactInteriorHolonomyEnergy (Atom)
open KnotHolonomy.Dots.Development.ManifoldConnections
open PhysicalTangentMetric PhysicalTangent
set_option maxHeartbeats 408000000
set_option maxRecDepth 94000
set_option synthInstance.maxHeartbeats 3600000

namespace KnotHolonomy.ProofExecution20261113.OriginalEachPhysicalLiftHasOneInjectiveSheetWithSmoothActualAtomCoefficientsAndOrdinaryReadings

universe u

/-- Restrict the inverse germ in the ordinary chart. Both the chart
radius and the prescribed open window are retained in the restriction. -/
private theorem inverse_window
    (α : Model 4 ≃ₜ Model 4)
    (F : OpenPartialHomeomorph (Model 4) (Model 4))
    (X : Set (Model 4)) (y w : Model 4) (R' : ℝ)
    (hX : IsOpen X) (hy : y ∈ X)
    (hR : 0 < R')
    (hs : α y ∈ F.source) (hw : F (α y) = w)
    (hg : ContDiffOn ℝ ∞ F.symm F.target)
    (ha : ContDiff ℝ ∞ α.symm) :
    let H := fun z => α.symm (F.symm z)
    let D := F.target ∩ (Metric.ball w R' ∩ H ⁻¹' X)
    IsOpen D ∧ w ∈ D ∧ H w = y ∧
      MapsTo H D X ∧ ContDiffOn ℝ ∞ H D := by
  intro H D
  have hsub : D ⊆ F.target := fun _ hz => hz.1
  have hH : ContDiffOn ℝ ∞ H F.target :=
    ha.comp_contDiffOn hg
  have hopen : IsOpen (F.target ∩ H ⁻¹' X) :=
    hH.continuousOn.isOpen_inter_preimage F.open_target hX
  have hD : IsOpen D := by
    have heq :
        D = (F.target ∩ H ⁻¹' X) ∩ Metric.ball w R' := by
      ext z
      exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩,
        fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    rw [heq]
    exact hopen.inter Metric.isOpen_ball
  have htarget : w ∈ F.target := hw ▸ F.map_source hs
  have hback : F.symm w = α y := by
    rw [← hw, F.left_inv hs]
  have hcenter : H w = y := by
    change α.symm (F.symm w) = y
    rw [hback, α.symm_apply_apply]
  have hpre : w ∈ H ⁻¹' X := by
    change H w ∈ X
    rw [hcenter]
    exact hy
  exact ⟨hD, ⟨htarget, Metric.mem_ball_self hR, hpre⟩,
    hcenter, fun _ hz => hz.2.2, hH.mono hsub⟩

/-- Match the restricted forward domain to the inverse window. The
source condition is necessary to recover the original lift. -/
private theorem matched_windows
    (α : Model 4 ≃ₜ Model 4)
    (F : OpenPartialHomeomorph (Model 4) (Model 4))
    (X : Set (Model 4)) (y w : Model 4) (R' : ℝ)
    (hX : IsOpen X) (hy : y ∈ X)
    (hR : 0 < R')
    (hs : α y ∈ F.source) (hw : F (α y) = w)
    (hf : ContDiffOn ℝ ∞ F F.source)
    (ha : ContDiff ℝ ∞ α) :
    let d := fun z => F (α z)
    let H := fun z => α.symm (F.symm z)
    let U := X ∩ α ⁻¹' (F.source ∩ F ⁻¹' Metric.ball w R')
    let D := F.target ∩ (Metric.ball w R' ∩ H ⁻¹' X)
    IsOpen U ∧ y ∈ U ∧ U ⊆ X ∧
      MapsTo d U D ∧ MapsTo H D U ∧
      LeftInvOn H d U ∧ RightInvOn H d D ∧
      ContDiffOn ℝ ∞ d U := by
  intro d H U D
  have ho : IsOpen (F.source ∩ F ⁻¹' Metric.ball w R') :=
    hf.continuousOn.isOpen_inter_preimage F.open_source Metric.isOpen_ball
  have hU : IsOpen U := hX.inter (ho.preimage α.continuous)
  have hyU : y ∈ U :=
    ⟨hy, hs, show F (α y) ∈ Metric.ball w R' from
      by rw [hw]; exact Metric.mem_ball_self hR⟩
  have hsource : MapsTo α U F.source := fun _ hz => hz.2.1
  have hleft : LeftInvOn H d U := by
    intro z hz
    change α.symm (F.symm (F (α z))) = z
    rw [F.left_inv (hsource hz), α.symm_apply_apply]
  have hcancel : ∀ z, α (H z) = F.symm z :=
    fun z => α.apply_symm_apply (F.symm z)
  have hright : RightInvOn H d D := by
    intro z hz
    change F (α (H z)) = z
    rw [hcancel, F.right_inv hz.1]
  have hforward : MapsTo d U D := by
    intro z hz
    refine ⟨F.map_source (hsource hz), hz.2.2, ?_⟩
    change H (d z) ∈ X
    rw [hleft hz]
    exact hz.1
  have hbackward : MapsTo H D U := by
    intro z hz
    refine ⟨hz.2.2, ?_, ?_⟩
    · rw [hcancel]
      exact F.map_target hz.1
    · change d (H z) ∈ Metric.ball w R'
      rw [hright hz]
      exact hz.2.1
  exact ⟨hU, hyU, fun _ hz => hz.1, hforward, hbackward, hleft,
    hright, hf.comp ha.contDiffOn hsource⟩

/-- Transport all section values through the very same inverse branch
used for the smooth fiber map in the ordinary chart. -/
private theorem sheet_readings
    {Y : Type} {Γ : Type*}
    (p q : Model 4 → Y) (a b : Γ → Model 4 → V)
    (α : Model 4 ≃ₜ Model 4)
    (F : OpenPartialHomeomorph (Model 4) (Model 4))
    (φ : Model 4 → V ≃ₗᵢ[ℝ] V)
    (U D : Set (Model 4))
    (hU : MapsTo α U F.source)
    (hD : D ⊆ F.target)
    (hg : ContDiffOn ℝ ∞ F.symm F.target)
    (hφ : ContDiffOn ℝ ∞
      (fun u => (φ u).toContinuousLinearEquiv.toContinuousLinearMap) F.source)
    (heq : ∀ u ∈ F.source, p u = q (F u) ∧
      ∀ γ, a γ u = φ u (b γ (F u))) :
    let d := fun z => F (α z)
    let τ := fun z => φ (F.symm z)
    ContDiffOn ℝ ∞
      (fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap) D ∧
    ∀ z ∈ U, p (α z) = q (d z) ∧
      ∀ γ, a γ (α z) = τ (d z) (b γ (d z)) := by
  intro d τ
  have hmap : MapsTo F.symm D F.source :=
    fun _ hz => F.map_target (hD hz)
  refine ⟨hφ.comp (hg.mono hD) hmap, ?_⟩
  intro z hz
  have hread := heq (α z) (hU hz)
  have htransport : τ (d z) = φ (α z) :=
    congrArg φ (F.left_inv (hU hz))
  rw [htransport]
  exact hread

/-- Pull back the atom parameter domain on its own chart, retaining
the ordinary chart frame for the actual two-form coefficients. -/
private theorem atom_on_sheet
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let χ := fun a : P => extChartAt (𝓡 4) a
    ∀ (a : P) (U : Set (Model 4)) (y : Model 4) (d : Model 4 → Model 4),
      let ρ := fun z => (χ a).symm (d z)
      IsOpen U → y ∈ U → ρ y = a →
      MapsTo d U (χ a).target → ContDiffOn ℝ ∞ d U →
      ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ ρ U →
      ∀ A : Atom S, a ∈ tsupport A.ζ →
          ∃ Ω : Set (Model 4), IsOpen Ω ∧ y ∈ Ω ∧ Ω ⊆ U ∧
            MapsTo ρ Ω (χ A.baseChart).source ∧
            MapsTo ((χ A.baseChart) ∘ ρ) Ω A.parameterOpen ∧
            ContDiffOn ℝ ∞ ((χ A.baseChart) ∘ ρ) Ω ∧
            ContDiffOn ℝ ∞ (A.ζ ∘ ρ) Ω ∧
            ∀ index : Fin 2 → Fin 4,
              ContDiffOn ℝ ∞ (fun z => A.η (ρ z) (fun j => chartFrame a (d z) (index j))) Ω := by
  intro G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro P χ a U y d ρ hU hy hcenter hmaps hd hρ A hsupport
  let c := χ A.baseChart
  let W := c.source ∩ c ⁻¹' A.parameterOpen
  let Ω := U ∩ ρ ⁻¹' W
  have hc : ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ c c.source := by
    simpa only [c, χ, extChartAt_source] using
      (contMDiffOn_extChartAt (I := 𝓡 4) (n := ∞) (x := A.baseChart))
  have hW : IsOpen W :=
    hc.continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_source A.baseChart) A.parameter_isOpen
  have hΩ : IsOpen Ω :=
    hρ.continuousOn.isOpen_inter_preimage hU hW
  have hbase : a ∈ W := A.support_reads a hsupport
  have hyΩ : y ∈ Ω := by
    refine ⟨hy, ?_⟩
    change ρ y ∈ W
    rw [hcenter]
    exact hbase
  have hsub : Ω ⊆ U := fun _ hz => hz.1
  have hs : MapsTo ρ Ω c.source := fun _ hz => hz.2.1
  have hp : MapsTo (c ∘ ρ) Ω A.parameterOpen := fun _ hz => hz.2.2
  have hchart : ContDiffOn ℝ ∞ (c ∘ ρ) Ω :=
    (hc.comp (hρ.mono hsub) hs).contDiffOn
  have hζ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ A.ζ := A.smoothζ
  have hweight : ContDiffOn ℝ ∞ (A.ζ ∘ ρ) Ω :=
    (hζ.comp_contMDiffOn (hρ.mono hsub)).contDiffOn
  refine ⟨Ω, hΩ, hyΩ, hsub, hs, hp, hchart, hweight, ?_⟩
  intro index
  have hη := A.smoothη a index
  have htarget : MapsTo d Ω (χ a).target :=
    fun _ hz => hmaps (hsub hz)
  exact hη.comp (hd.mono hsub) htarget

theorem around_the_actual_lift_one_injective_sheet_transports_all_sections_and_the_actual_smooth_atom_coefficients :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A₀ : ℕ → Fin 4 → Model 4 → V)
      (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4)
      (X : Set (Model 4)) (y : Model 4) (a : P) (R' : ℝ) (A' : ℕ → Fin 4 → Model 4 → V),
      let q := proj i ∘ α
      let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
      SameOriginalChartRows S x i R A₀ → SameOriginalChartRows S x (.inl a) R' A' →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' ClosedBall ⊆ Metric.ball (ctr i) R →
      IsOpen X → X ⊆ B₂ → y ∈ X → q y = a.val →
      ∃ (U D : Set (Model 4)) (d H : Model 4 → Model 4) (τ : Model 4 → V ≃ₗᵢ[ℝ] V),
        let ρ := fun z => (χ a).symm (d z)
        IsOpen U ∧ y ∈ U ∧ U ⊆ X ∧ InjOn q U ∧
        IsOpen D ∧ χ a a ∈ D ∧ D ⊆ (χ a).target ∧
        (∀ z ∈ D, (χ a).symm z ∈ (T a).baseSet) ∧
        MapsTo d U D ∧ MapsTo H D U ∧ LeftInvOn H d U ∧ RightInvOn H d D ∧
        d y = χ a a ∧ ContDiffOn ℝ ∞ d U ∧ ContDiffOn ℝ ∞ H D ∧
        ContDiffOn ℝ ∞ (fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap) D ∧
        ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ ρ U ∧
        (∀ z ∈ U, q z = (ρ z).val ∧
          ∀ Y : ASDAdjoint.Section E, obs i Y (α z) = τ (d z) (obs (.inl a) Y (d z))) ∧
        ∀ A : Atom S, a ∈ tsupport A.ζ →
          ∃ Ω : Set (Model 4), IsOpen Ω ∧ y ∈ Ω ∧ Ω ⊆ U ∧
            MapsTo ρ Ω (χ A.baseChart).source ∧
            MapsTo ((χ A.baseChart) ∘ ρ) Ω A.parameterOpen ∧
            ContDiffOn ℝ ∞ ((χ A.baseChart) ∘ ρ) Ω ∧
            ContDiffOn ℝ ∞ (A.ζ ∘ ρ) Ω ∧
            ∀ index : Fin 2 → Fin 4,
              ContDiffOn ℝ ∞ (fun z => A.η (ρ z) (fun j => chartFrame a (d z) (index j))) Ω := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  let : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs hG x i R A₀ L t α X y a R' A' q B₂
    hi hj ht hα himage hX hsmall hy hbase
  let w := χ a a
  let Ω := Metric.ball (ctr i) R
  have hclosed : B₂ ⊆ ClosedBall := by
    intro z hz
    have hdist : dist z (0 : Model 4) < (1 / 8 : ℝ) :=
      Metric.mem_ball.mp hz
    exact Metric.mem_closedBall.mpr (hdist.le.trans (by norm_num))
  have hinside : MapsTo α X Ω := by
    intro z hz
    exact himage ⟨z, hclosed (hsmall hz), rfl⟩
  have hR : 0 < R' := hj.1
  have hordinary :
      Metric.closedBall w R' ⊆
        (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet) :=
    hj.2.1
  have hw : w ∈ Metric.ball (ctr (.inl a)) R' :=
    Metric.mem_ball_self hR
  have hcenter : (χ a).symm w = a :=
    extChartAt_to_inv (I := 𝓡 4) a
  have heq : proj i (α y) = proj (.inl a) w := by
    change q y = ((χ a).symm w).val
    rw [hcenter]
    exact hbase
  obtain ⟨F, φ, r, hs, hFw, hoverlap⟩ :=
    the_three_original_chart_pairs_have_their_actual_physical_germ_and_transport_every_adjoint_section
      S hG x i (.inl a) R R' A₀ A' hi hj
      (fun _ _ => ⟨a, rfl⟩) (α y) (hinside hy) w hw heq
  obtain ⟨hF, hFinv, hφ, _, hread, _⟩ := hoverlap
  obtain ⟨_, _, ha, hainv, _⟩ :=
    the_actual_section_evaluation_reads_every_adjoint_value_on_the_normalized_regular_and_axis_cores
      S hG x i R A₀ hi L t α ht hα himage
  let H := fun z => α.symm (F.symm z)
  let D := F.target ∩ (Metric.ball w R' ∩ H ⁻¹' X)
  let τ := fun z => φ (F.symm z)
  have htarget : D ⊆ F.target := fun _ hz => hz.1
  have hchart : D ⊆ (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet) :=
    fun _ hz => hordinary (Metric.ball_subset_closedBall hz.2.1)
  let d := fun z => F (α z)
  let U := X ∩ α ⁻¹' (F.source ∩ F ⁻¹' Metric.ball w R')
  let ρ := fun z => (χ a).symm (d z)
  have hsource : MapsTo α U F.source := fun _ hz => hz.2.1
  obtain ⟨hopen, hwD, _, _, hH⟩ :=
    inverse_window α F X y w R' hX hy hR hs hFw hFinv hainv
  obtain ⟨hU, hyU, hsub, hforward, hback, hleft, hright, hd⟩ :=
    matched_windows α F X y w R' hX hy hR hs hFw hF ha
  obtain ⟨hτ, hsections⟩ :=
    sheet_readings (proj i) (proj (.inl a)) (obs i) (obs (.inl a))
      α F φ U D hsource htarget hFinv hφ hread
  have hmaps : MapsTo d U (χ a).target :=
    fun _ hz => (hchart (hforward hz)).1
  have hρ : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ ρ U :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a).comp
      hd.contMDiffOn hmaps
  have hρy : ρ y = a := by
    change (χ a).symm (F (α y)) = a
    rw [hFw]
    exact hcenter
  have hprojection : ∀ z ∈ U, q z = (ρ z).val :=
    fun z hz => (hsections z hz).1
  have hinj : InjOn q U := by
    intro z hz v hv he
    have hsame : ρ z = ρ v := by
      apply Subtype.ext
      exact (hprojection z hz).symm.trans (he.trans (hprojection v hv))
    have hcoord : d z = d v := by
      calc
        d z = χ a (ρ z) := ((χ a).right_inv (hmaps hz)).symm
        _ = χ a (ρ v) := congrArg (χ a) hsame
        _ = d v := (χ a).right_inv (hmaps hv)
    exact (hleft hz).symm.trans ((congrArg H hcoord).trans (hleft hv))
  exact ⟨U, D, d, H, τ, hU, hyU, hsub, hinj, hopen, hwD,
    fun _ hz => (hchart hz).1, fun _ hz => (hchart hz).2,
    hforward, hback, hleft, hright, hFw, hd, hH, hτ, hρ, hsections,
    atom_on_sheet S a U y d hU hyU hρy hmaps hd hρ⟩

end KnotHolonomy.ProofExecution20261113.OriginalEachPhysicalLiftHasOneInjectiveSheetWithSmoothActualAtomCoefficientsAndOrdinaryReadings
