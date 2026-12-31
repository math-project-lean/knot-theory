import KnotHolonomy.ProofExecution20261113.OriginalOneMeasurableExtensionAndTheActualFiniteGroupReadEveryRegularOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
  KnotHolonomy.FullContracts20261013
  KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
  KnotHolonomy.Dots.Development.ImmersedCobordism
  KnotHolonomy.Dots.Development.SingularAnalysis
  KnotHolonomy.Analysis.SU2AngularConnection
  KnotHolonomy.ProofExecution20261113
  KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
  KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 950000

open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameConjugatedDeckActsOnEverySmallRegularPhysicalWindow

universe u

theorem the_same_conjugated_deck_acts_on_every_small_regular_physical_window :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (_hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let Ω := Metric.ball c R;
      let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s);
      let μρ := ((volume : Measure (Model 4)).restrict Ω).withDensity
        (fun z => ENNReal.ofReal (ρ z));
      let W : Set P := {p | p.val ∈ C.chart.target ∧ dist (C.chart.symm p.val) c < R};
      0 < ν → 0 < R → Metric.closedBall c R ⊆ U →
      D = U \ {z | ASDGeometry.normalProjection z = 0} ∧
      ContDiff ℝ ∞ ρ ∧ (∀ z, 0 < ρ z) ∧ MeasurableSet W ∧
      (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D) ∧
      ∃ q : Model 4 → P, Measurable q ∧ Measure.map q μρ = S.measure.restrict W ∧
        (∀ y, ∀ hy : y ∈ D, q y = ASDAdjoint.coverPoint ν C ⟨y,hy⟩) ∧
        ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
            (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (hfin : Fintype Γ),
          letI : Fintype Γ := hfin;
          let O := fun γ : Γ => γ.val.1.toHomeomorph;
          (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
          (∀ δ, MeasurePreserving (O δ) volume volume) ∧
          (∀ δ, O δ '' Ω = Ω) ∧
          (∀ δ, MapsTo (O δ) D D) ∧
          (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) ∧
          ∀ (b : Model 4) (L : Model 4 ≃L[ℝ] Model 4)
              (V : Set (Model 4)) (χ : Model 4 → ℝ × Model 3),
            let α := actualAffineCoordinateEquiv b L;
            let κ := fun (δ : Γ) (z : Model 4) => α.symm (O δ (α z));
            let D₁ := fun z : Model 4 => ∑ δ : Γ, ρ ((O δ).symm (α z));
            α '' V ⊆ D →
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ q (α x) = q (α y)) →
            (∀ δ, ContDiff ℝ 1 (κ δ)) ∧
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) ∧
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) ∧
            ContDiff ℝ ∞ D₁ ∧ (∀ z, 0 < D₁ z) := by
  classical
  intro K disk ν omega S G P
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  let : MeasurableSpace P := borel P
  intro hG s R C c U D Ω ρ μρ W hν hR hU
  obtain ⟨hoff,hρ,hpos,hW,hflat,q,hq,hmap,hpoint,Γ,hfin,hmul,hpres,hball,hstable,horbit⟩ :=
    OriginalOneMeasurableExtensionAndTheActualFiniteGroupReadEveryRegularOrbit.one_measurable_extension_and_the_actual_finite_group_read_every_regular_orbit
      S hG s R hν hR hU
  let : Fintype Γ := hfin
  let O := fun γ : Γ => γ.val.1.toHomeomorph
  refine ⟨hoff,hρ,hpos,hW,hflat,q,hq,hmap,hpoint,Γ,hfin,
    hmul,hpres,hball,hstable,horbit,?_⟩
  intro b L V χ α κ D₁ hV hχ
  have hα : ContDiff ℝ ∞ α := by
    change ContDiff ℝ ∞ (fun x : Model 4 => b + L x)
    exact contDiff_const.add L.contDiff
  have hβ : ContDiff ℝ ∞ α.symm := by
    change ContDiff ℝ ∞ (fun x : Model 4 => L.symm (x - b))
    exact L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hO (δ : Γ) : ContDiff ℝ ∞ (O δ) :=
    δ.val.1.toContinuousLinearEquiv.contDiff
  have hOinv (δ : Γ) : ContDiff ℝ ∞ (O δ).symm :=
    δ.val.1.symm.toContinuousLinearEquiv.contDiff
  have hact (δ : Γ) (x : Model 4) : α (κ δ x) = O δ (α x) :=
    α.apply_symm_apply _
  have hmem (x : Model 4) (hx : x ∈ V) : α x ∈ D :=
    hV ⟨x,hx,rfl⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro δ
    have hsmooth : ContDiff ℝ ∞ (κ δ) :=
      hβ.comp ((hO δ).comp hα)
    exact hsmooth.of_le (by simp)
  · intro δ γ x
    apply α.injective
    rw [hact,hact,hact]
    exact hmul δ γ (α x)
  · intro x hx y hy
    refine (hχ x hx y hy).trans ?_
    refine (horbit (α x) (hmem x hx) (α y) (hmem y hy)).trans ?_
    constructor
    · rintro ⟨δ,hδ⟩
      exact ⟨δ,α.injective ((hact δ x).trans hδ)⟩
    · rintro ⟨δ,hδ⟩
      exact ⟨δ,(hact δ x).symm.trans (congrArg α hδ)⟩
  · change ContDiff ℝ ∞ (fun z : Model 4 => ∑ δ : Γ, ρ ((O δ).symm (α z)))
    exact ContDiff.sum fun δ _ => hρ.comp ((hOinv δ).comp hα)
  · intro z
    change 0 < ∑ δ : Γ, ρ ((O δ).symm (α z))
    exact Finset.sum_pos (fun δ _ => hpos ((O δ).symm (α z)))
      ⟨1,Finset.mem_univ _⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (_hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let Ω := Metric.ball c R;
      let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s);
      let μρ := ((volume : Measure (Model 4)).restrict Ω).withDensity
        (fun z => ENNReal.ofReal (ρ z));
      let W : Set P := {p | p.val ∈ C.chart.target ∧ dist (C.chart.symm p.val) c < R};
      0 < ν → 0 < R → Metric.closedBall c R ⊆ U →
      D = U \ {z | ASDGeometry.normalProjection z = 0} ∧
      ContDiff ℝ ∞ ρ ∧ (∀ z, 0 < ρ z) ∧ MeasurableSet W ∧
      (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D) ∧
      ∃ q : Model 4 → P, Measurable q ∧ Measure.map q μρ = S.measure.restrict W ∧
        (∀ y, ∀ hy : y ∈ D, q y = ASDAdjoint.coverPoint ν C ⟨y,hy⟩) ∧
        ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
            (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (hfin : Fintype Γ),
          letI : Fintype Γ := hfin;
          let O := fun γ : Γ => γ.val.1.toHomeomorph;
          (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
          (∀ δ, MeasurePreserving (O δ) volume volume) ∧
          (∀ δ, O δ '' Ω = Ω) ∧
          (∀ δ, MapsTo (O δ) D D) ∧
          (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) ∧
          ∀ (b : Model 4) (L : Model 4 ≃L[ℝ] Model 4)
              (V : Set (Model 4)) (χ : Model 4 → ℝ × Model 3),
            let α := actualAffineCoordinateEquiv b L;
            let κ := fun (δ : Γ) (z : Model 4) => α.symm (O δ (α z));
            let D₁ := fun z : Model 4 => ∑ δ : Γ, ρ ((O δ).symm (α z));
            α '' V ⊆ D →
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ q (α x) = q (α y)) →
            (∀ δ, ContDiff ℝ 1 (κ δ)) ∧
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) ∧
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) ∧
            ContDiff ℝ ∞ D₁ ∧ (∀ z, 0 < D₁ z) := the_same_conjugated_deck_acts_on_every_small_regular_physical_window.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameConjugatedDeckActsOnEverySmallRegularPhysicalWindow
