import KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalTwoFormMomentIsSmoothInTheSameMetricChart
import KnotHolonomy.ProofExecution20261113.OriginalTheActualRegularPairSatisfiesOneSignedExteriorMoment
import KnotHolonomy.ProofExecution20261113.OriginalOneRegularCyclicPairingUsesTheSamePhysicalTestAndOrientation
import KnotHolonomy.ProofExecution20261113.OriginalAnAffineCenterTransportsAllFourActualWeakTestsWithOneJacobian
import Mathlib.Analysis.Calculus.ContDiff.WithLp

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Classical _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 8100

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualReflectedForcingIsLocallyTheSameSmoothColor

universe u

open private ae_in_coordinates from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualRegularPairSatisfiesOneSignedExteriorMoment
open private affine_window_map from
  KnotHolonomy.ProofExecution20261113.OriginalAnAffineCenterTransportsAllFourActualWeakTestsWithOneJacobian

/- Pass the equality itself through the chart. In particular the chosen
representative of the Lp element is not required to be continuous, and
no measurability hypothesis on the exceptional set is needed. -/
private theorem chart_reads_agree
    {P : Type*} [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) (c : PartialEquiv P V) (ρ : V → ℝ)
    (hs : MeasurableSet c.source) (ht : IsOpen c.target)
    (hc : ContinuousOn c c.source) (hi : ContinuousOn c.symm c.target)
    (hmap : Measure.map c (μ.restrict c.source) =
      ((volume : Measure V).withDensity (fun w => ENNReal.ofReal (ρ w))).restrict c.target)
    (hρ : ContinuousOn ρ c.target)
    (hpos : ∀ w ∈ c.target, 0 < ρ w)
    (f g : P → EuclideanSpace ℝ (Fin 6))
    (heq : f =ᵐ[μ] g) :
    (fun w => f (c.symm w)) =ᵐ[volume.restrict c.target] (fun w => g (c.symm w)) := by
  exact ae_in_coordinates μ c ρ hs hc hi hmap ht.measurableSet (Set.Subset.refl _)
    hρ hpos (T := fun q => f q = g q) heq

/- The exceptional set of the color vector pulls back along the very
same affine map used for the adjoint equation. The scale in the measure
identity is irrelevant for this implication. -/
private theorem affine_reads_agree
    (x : V) (J : V ≃L[ℝ] V) (K : Set V) (hK : MeasurableSet K)
    (f g : V → C) (h : f =ᵐ[volume.restrict K] g) :
    let φ := fun z : V => x + J z
    f ∘ φ =ᵐ[volume.restrict (φ ⁻¹' K)] g ∘ φ := by
  intro φ
  let μ := (volume : Measure V).restrict (φ ⁻¹' K)
  obtain ⟨d, _, hd⟩ := affine_window_map x J K hK
  have hmap : Measure.map φ μ = ENNReal.ofReal d • volume.restrict K := hd
  have hpush : ∀ᵐ w ∂Measure.map φ μ, f w = g w := by
    rw [hmap]
    exact Measure.ae_smul_measure h _
  have hφ : Continuous φ := continuous_const.add J.continuous
  exact ae_of_ae_map hφ.measurable.aemeasurable hpush

/-- Only the first color is used, and its scalar slot vanishes. -/
private def first_color (h : V → Fin 3 → ℝ) (w : V) : C :=
  WithLp.toLp 2 (fun p : I => if p.1 = 0 then Fin.cases (0 : ℝ) (h w) p.2 else 0)

/-- Check each of the four slots at the active color, leaving the
remaining colors identically zero. -/
private theorem first_color_smooth
    (K : Set V) (h : V → Fin 3 → ℝ)
    (hs : ∀ t, ContDiffOn ℝ ∞ (fun w => h w t) K) :
    ContDiffOn ℝ ∞ (first_color h) K := by
  apply (contDiffOn_piLp 2).mpr
  rintro ⟨i, k⟩
  change ContDiffOn ℝ ∞ (fun w => if i = 0 then Fin.cases (0 : ℝ) (h w) k else (0 : ℝ)) K
  by_cases hi : i = 0
  · subst i
    change ContDiffOn ℝ ∞ (fun w => (Fin.cases (0 : ℝ) (h w) k : ℝ)) K
    cases k using Fin.cases with
    | zero => exact contDiffOn_const
    | succ t => exact hs t
  · simp only [hi, ite_false]
    exact contDiffOn_const

/- First change the six physical components once, before testing the
three different forms. This uses just one common exceptional set. -/
private theorem moments_agree
    (K : Set V) (a : ℝ) (ρ : V → ℝ)
    (b : Fin 3 → V → EuclideanSpace ℝ (Fin 6))
    (f g : V → EuclideanSpace ℝ (Fin 6))
    (h : f =ᵐ[volume.restrict K] g) :
    let H := fun (v : V → EuclideanSpace ℝ (Fin 6)) (w : V) (t : Fin 3) =>
      a * (ρ w * ⟪v w, b t w⟫_ℝ)
    first_color (H f) =ᵐ[volume.restrict K] first_color (H g) := by
  intro H
  filter_upwards [h] with w hw
  have hrow : H f w = H g w := by
    funext t
    change a * (ρ w * ⟪f w, b t w⟫_ℝ) = a * (ρ w * ⟪g w, b t w⟫_ℝ)
    rw [hw]
  unfold first_color
  rw [hrow]

/-- Assemble the smooth representative on the full inverse image of
the chart target. There is no second choice of center or frame here. -/
private theorem smooth_affine_color
    (K : Set V) (hK : IsOpen K) (x : V) (hx : x ∈ K)
    (J : V ≃L[ℝ] V) (f : V → C) (h : V → Fin 3 → ℝ)
    (hs : ∀ t, ContDiffOn ℝ ∞ (fun w => h w t) K)
    (heq : f =ᵐ[volume.restrict K] first_color h) :
    let φ := fun z : V => x + J z
    ∃ (U : Set V) (g : V → C), IsOpen U ∧ (0 : V) ∈ U ∧
      ContDiffOn ℝ ∞ g U ∧ (f ∘ φ =ᵐ[volume.restrict U] g) := by
  intro φ
  let U := φ ⁻¹' K
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.add J.contDiff
  have hopen : IsOpen U := hK.preimage hφ.continuous
  have hzero : (0 : V) ∈ U := by
    change x + J 0 ∈ K
    rw [map_zero, add_zero]
    exact hx
  have hm : MapsTo φ U K := fun _ hz => hz
  have hc := first_color_smooth K h hs
  refine ⟨U, first_color h ∘ φ, hopen, hzero, hc.comp hφ.contDiffOn hm, ?_⟩
  exact affine_reads_agree x J K hK.measurableSet f (first_color h) heq

theorem the_actual_reflected_forcing_is_locally_the_same_smooth_color :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : Forms) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : Forms //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ p : P,
      let c := extChartAt (𝓡 4) p;
      let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
        fun q => mfderiv (𝓡 4) (𝓡 4) c q;
      let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
      let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
        fun V i k => (V k).ofLp i;
      let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target z;
      ∀ x ∈ c.target,
        ∀ (J : V ≃L[ℝ] V) (β : Fin 3 → Core) (s₁ : ℝ) (γ : Forms) (f : H₂),
          ContDiffOn ℝ ∞ (fun w => (γ (c.symm w)).compContinuousLinearMap (E w)) c.target →
          ((fun q => f q) =ᵐ[μ] readZero γ) →
            let s₀ := ε (c.symm x);
            let D := mat (F x);
            let f' := fun w : Model 4 => f (c.symm w);
            let h := fun (w : Model 4) (t : Fin 3) =>
              -(s₀ * s₁ * D.det) * (ρ w * ⟪f' w, readZero (β t).val (c.symm w)⟫_ℝ);
            let fc := fun w : V => (WithLp.toLp 2
              (fun p : I => if p.1 = 0 then Fin.cases (0 : ℝ) (h w) p.2 else 0) : C);
            let φ := fun z : V => x + J z;
            let f'c := fc ∘ φ;
            ∃ (U : Set V) (g : V → C), IsOpen U ∧ (0 : V) ∈ U ∧
              ContDiffOn ℝ ∞ g U ∧ (f'c =ᵐ[volume.restrict U] g) := by
  intro K₀ disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ V₂ V₃ H₂ Forms ε e Dref tensor hodge readZero readOne Core
    hFrames p c j F mat ρ E x hx J β s₁ γ f hγ hf s₀ D f' h fc φ f'c

  -- The zero test has empty support, so the smoothness conclusion
  -- applies to each chosen core form regardless of the pairing radius.
  obtain ⟨δ, _, _, _, _, htest⟩ :=
    OriginalOneRegularCyclicPairingUsesTheSamePhysicalTestAndOrientation.one_regular_cyclic_pairing_uses_the_same_physical_test_and_orientation
      S hS hFrames p x hx
  have hzero : tsupport (fun _ : Model 4 => (0 : ℝ)) ⊆ Metric.closedBall x δ := by
    change tsupport (0 : Model 4 → ℝ) ⊆ _
    rw [tsupport_zero]
    exact empty_subset _
  let B := fun (t : Fin 3) (w : Model 4) =>
    ((β t).val (c.symm w)).compContinuousLinearMap (E w)
  have hB (t : Fin 3) : ContDiffOn ℝ ∞ (B t) c.target :=
    (htest (fun _ => (0 : ℝ)) contDiff_const HasCompactSupport.zero hzero (β t)).1

  -- Keep the determinant and both signs fixed at the original center.
  let a := -(s₀ * s₁ * D.det)
  let v := fun w : Model 4 => readZero γ (c.symm w)
  let b := fun (t : Fin 3) (w : Model 4) => readZero (β t).val (c.symm w)
  let H := fun (w : Model 4) (t : Fin 3) => a * (ρ w * ⟪v w, b t w⟫_ℝ)
  have hmoment (t : Fin 3) :
      ContDiffOn ℝ ∞ (fun w => ρ w * ⟪v w, b t w⟫_ℝ) c.target :=
    OriginalEveryPhysicalTwoFormMomentIsSmoothInTheSameMetricChart.every_physical_two_form_moment_is_smooth_in_the_same_metric_chart
      S hS hFrames p γ (β t).val hγ (hB t)
  have hH (t : Fin 3) : ContDiffOn ℝ ∞ (fun w => H w t) c.target :=
    contDiffOn_const.mul (hmoment t)

  -- Positivity holds on the whole target. Thus the physical a.e.
  -- equality may be used with unweighted Euclidean volume there.
  have ht : IsOpen c.target := isOpen_extChartAt_target p
  have hs : MeasurableSet c.source :=
    (isOpen_extChartAt_source (I := 𝓡 4) p).measurableSet
  have hc : ContinuousOn c c.source := continuousOn_extChartAt (I := 𝓡 4) p
  have hi : ContinuousOn c.symm c.target := continuousOn_extChartAt_symm (I := 𝓡 4) p
  have hmap : Measure.map c (μ.restrict c.source) =
      ((volume : Measure (Model 4)).withDensity (fun w => ENNReal.ofReal (ρ w))).restrict c.target :=
    hS.volume p
  have hρ : ContinuousOn ρ c.target :=
    (AdjointCoordinateDensity.density_contDiffOn (G := G) g p).continuousOn
  have hpos : ∀ w ∈ c.target, 0 < ρ w :=
    fun w hw => AdjointCoordinateDensity.density_pos (G := G) g p w hw
  have hcoord : f' =ᵐ[volume.restrict c.target] v :=
    chart_reads_agree μ c ρ hs ht hc hi hmap hρ hpos (fun q => f q) (readZero γ) hf
  have hcolor : fc =ᵐ[volume.restrict c.target] first_color H :=
    moments_agree c.target a ρ b f' v hcoord
  exact smooth_affine_color c.target ht x hx J fc H hH hcolor

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : Forms) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : Forms //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ p : P,
      let c := extChartAt (𝓡 4) p;
      let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
        fun q => mfderiv (𝓡 4) (𝓡 4) c q;
      let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
      let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
        fun V i k => (V k).ofLp i;
      let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target z;
      ∀ x ∈ c.target,
        ∀ (J : V ≃L[ℝ] V) (β : Fin 3 → Core) (s₁ : ℝ) (γ : Forms) (f : H₂),
          ContDiffOn ℝ ∞ (fun w => (γ (c.symm w)).compContinuousLinearMap (E w)) c.target →
          ((fun q => f q) =ᵐ[μ] readZero γ) →
            let s₀ := ε (c.symm x);
            let D := mat (F x);
            let f' := fun w : Model 4 => f (c.symm w);
            let h := fun (w : Model 4) (t : Fin 3) =>
              -(s₀ * s₁ * D.det) * (ρ w * ⟪f' w, readZero (β t).val (c.symm w)⟫_ℝ);
            let fc := fun w : V => (WithLp.toLp 2
              (fun p : I => if p.1 = 0 then Fin.cases (0 : ℝ) (h w) p.2 else 0) : C);
            let φ := fun z : V => x + J z;
            let f'c := fc ∘ φ;
            ∃ (U : Set V) (g : V → C), IsOpen U ∧ (0 : V) ∈ U ∧
              ContDiffOn ℝ ∞ g U ∧ (f'c =ᵐ[volume.restrict U] g) := the_actual_reflected_forcing_is_locally_the_same_smooth_color.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualReflectedForcingIsLocallyTheSameSmoothColor
