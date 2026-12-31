import KnotHolonomy.ProofExecution20261113.OriginalOneFiniteFamilyOfSmoothLinearReadingsReturnsEveryGaugedTwoFormFromThePriorWindowToTheMovingWindow
import KnotHolonomy.ProofExecution20261113.OriginalTheWholeWeightedSeriesAndItsDerivativeBoundsTransferAtOnceThroughEveryFixedFiniteSmoothReading
import KnotHolonomy.ProofExecution20261113.OriginalTheTrueBodySeriesSatisfiesBothTheSixPhysicalEstimatesAndTheFinalTranslatedCondition

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm

open OriginalRegularWindowsReadEveryOrdinaryTargetAndItsActualPhysicalTangent
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover actualOrdered)
open PhysicalTangentMetric PhysicalTangent
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 431000000
set_option maxRecDepth 110000
set_option synthInstance.maxHeartbeats 3600000
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
set_option maxRecDepth 125000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 5200
open OriginalBothActualFrameObservationsOfTheSameTwoFormAgreeThroughTheFullJacobianOnEveryPhysicalOverlap
set_option maxHeartbeats 310000000
set_option maxRecDepth 105000
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4)
open OriginalOneFiniteFamilyOfSmoothLinearReadingsReturnsEveryGaugedTwoFormFromThePriorWindowToTheMovingWindow OriginalTheWholeWeightedSeriesAndItsDerivativeBoundsTransferAtOnceThroughEveryFixedFiniteSmoothReading
open private translated_estimate_of_local_representatives from
  KnotHolonomy.ProofExecution20261113.OriginalTheTrueBodySeriesSatisfiesBothTheSixPhysicalEstimatesAndTheFinalTranslatedCondition
set_option maxHeartbeats 822000000
set_option maxRecDepth 156000
set_option synthInstance.maxSize 7000
set_option synthInstance.maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryTimedSeriesAndItsFinalTranslatedBoundsReturnAtOnceToTheActualMovingGauge

universe u

theorem the_sixteen_prior_estimates_give_all_local_time_orders_and_the_final_packet_in_the_moving_gauge :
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
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let read := fun (i : I) (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : P => (T a).continuousLinearMapAt ℝ ((χ a).symm z)
          (Y ((χ a).symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    ∀ (i j : I) (α β : Model 4 ≃ₜ Model 4)
      (F H : OpenPartialHomeomorph (Model 4) (Model 4)) (σ : Model 4 → V ≃ₗᵢ[ℝ] V),
      H.source = α ⁻¹' F.source → H.target = β ⁻¹' F.target →
      (∀ x, β (H x) = F (α x)) →
      (∀ x ∈ F.source, proj i x = proj j (F x)) →
      (∀ x ∈ H.source, ∀ γ, obs i γ (α x) = σ x (obs j γ (β (H x)))) →
      ContDiffOn ℝ ∞ F.symm F.target → ContDiffOn ℝ ∞ H.symm H.target →
      ContDiffOn ℝ ∞ (fun x => (σ x).toContinuousLinearEquiv.toContinuousLinearMap) H.source →
    ∀ (D : Set (Model 4)), IsOpen D → D ⊆ H.target →
      ContDiffOn ℝ ∞ β D → MapsTo β D (valid j) → MapsTo (α ∘ H.symm) D (valid i) →
    ∀ (K K₀ : Set E4), IsCompact K → Convex ℝ K → K ⊆ D →
      MapsTo H.symm K (interior K₀) →
    ∀ (U₀ U : ℕ → E4 → SU2),
      (∀ n, ∀ y ∈ K, ∀ v, actualAd (U₀ n (H.symm y)) (σ (H.symm y) v) =
        σ (H.symm y) (actualAd (U n y) v)) →
    ∀ (p : ℝ) (nextStep : Prop), 0 < p → p ≤ 1 →
    let control := fun (W : Set E4) (L : ℝ) (f : E4 → V) =>
      (∀ x ∈ W, ‖f x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
        ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    let diff₁ := fun (f : E4 → V) (x y h : E4) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third := fun (K : Set E4) (C : ℝ) (f : E4 → V) =>
      ∀ x ∈ K, ∀ y ∈ K, ∀ h v : E4, ‖v‖ ≤ 1 →
        x+h ∈ K → y+h ∈ K → x+v ∈ K → y+v ∈ K →
        x+v+h ∈ K → y+v+h ∈ K →
        ‖diff₁ f (x+v) (y+v) h - diff₁ f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
    let ctl := fun (U : Set E4) (L : ℝ) (g : E4 → V) =>
      (∀ x ∈ U, ‖g x‖ ≤ L) ∧
      (∀ x ∈ U, ∀ y ∈ U, ‖g x - g y‖ ≤ L * dist x y ^ (1 : ℝ)) ∧
      (∀ x ∈ U, HasFDerivAt g (fderiv ℝ g x) x ∧ ‖fderiv ℝ g x‖ ≤ L) ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ L * dist x y ^ (1 : ℝ)
    let diff := fun (u : E4 → V) (x y h : E4) =>
      (u (x + h) - u x) - (u (y + h) - u y)
    let packet := fun (U : Set E4) (f : ℕ → E4 → V) =>
      (∃ L : ℝ, 0 < L ∧ ∀ n, ctl U L (f n)) ∧
      ∃ (u : ℕ → ℕ → E4 → V) (D₀ c : ℕ → ℝ),
        (∀ i, 0 ≤ D₀ i) ∧ Summable (fun i => ‖c i‖ * D₀ i) ∧
        (∀ n i, ctl U (D₀ i) (u n i)) ∧
        (∀ n, ∀ x ∈ U, f n x = ∑' i, c i • u n i x) ∧
    (∀ i, ∀ z ∈ U, ∀ ε : ℝ, 0 < ε →
      ∃ η : ℝ, 0 < η ∧
        ∀ n, ∀ x ∈ Metric.ball z η, ∀ y ∈ Metric.ball z η, ∀ v : E4, ‖v‖ < η →
          ∀ᶠ h : E4 in 𝓝 0,
            ‖diff (u n i) (x + v) (y + v) h - diff (u n i) x y h‖ ≤
              ε * dist x y * ‖h‖)
    ∀ (c : ℕ → ℝ) (weight : ℕ → Completion.Ambient disk → ℝ)
      (Y : ℕ → ℕ → ℕ → ASDClosedGraph.TwoForm E)
      (W : ℕ → ℕ → ASDClosedGraph.TwoForm E),
      let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
      let prior := fun (d : Fin 4 × Fin 4) n z T₁ =>
        actualAd (U₀ n z) (read i (plus T₁) (α z) d.1 d.2)
      let atom := fun d n h m z => weight h (proj i (α z)) • prior d n z (Y n m h)
      let f := fun d n h z => limUnder atTop (fun m => atom d n h m z)
      let total := fun d n z => ∑' h, c h • f d n h z
      (∀ d, ∃ (R : ℕ → ℝ) (B : ℝ),
        0 < B ∧ (∀ h, 0 ≤ R h) ∧ Summable (fun h => ‖c h‖ * R h) ∧
        (∀ n h, ∀ z ∈ K₀, Tendsto (fun m => atom d n h m z) atTop (𝓝 (f d n h z))) ∧
        (∀ n h, control (interior K₀) (R h) (f d n h)) ∧
        (∀ n, control (interior K₀) B (total d n)) ∧
        (∀ n, ∀ z ∈ K₀, Tendsto (fun m => prior d n z (W n m)) atTop (𝓝 (total d n z)))) →
    ∀ (k l : Fin 4),
      let entry := fun n z T₁ => actualAd (U n z) (read j (plus T₁) (β z) k l)
      let row := fun n h m z => weight h (proj j (β z)) • entry n z (Y n m h)
      let L₀ := fun n z => limUnder atTop (fun m => entry n z (W n m))
      (∀ n, ∀ z ∈ K, Tendsto (fun m => entry n z (W n m)) atTop (𝓝 (L₀ n z))) ∧
      (∃ B : ℝ, 0 < B ∧ ∀ n, control (interior K) B (L₀ n)) ∧
      (p = 1 → nextStep →
        (∀ h, ∀ z ∈ interior K, ∃ r C₁ : ℝ, 0 < r ∧ 0 < C₁ ∧ ∀ n, ∃ f₁ : E4 → V,
          (∀ x ∈ Metric.ball z r, Tendsto (fun m => row n h m x) atTop (𝓝 (f₁ x))) ∧
          third (Metric.ball z r) C₁ f₁) →
        packet (interior K) L₀) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro I C χ T proj obs read valid i j α β F H σ hs ht hrel hproj hobs
    hF hH hσ D hD hsub hβ hj hi
    K K₀ hk hc hko hmap U₀ U hg p step hp hp1 control diff₁ third ctl diff packet
    c weight Y W plus prior atom f total hprior k l entry row L₀
  obtain ⟨A, ha, hread⟩ :=
    all_actual_two_form_observations_come_back_by_the_same_smooth_linear_maps_before_any_gauges_or_entries
      S i j α β F H σ hs ht hrel hproj hobs hF hH hσ D hD hsub hβ hj hi k l
  choose R B hB hR hsum₀ hatom hf hL hW using hprior
  let Q : E4 → E4 := H.symm
  have hq : ContDiffOn ℝ ∞ Q D := hH.mono hsub
  let u := fun n h z => ∑ d, A d z (f d n h (Q z))
  let L := fun n z => ∑ d, A d z (total d n (Q z))
  have project (n : ℕ) (z : E4) (hz : z ∈ K) (Z : ASDClosedGraph.TwoForm E) :
      entry n z Z = ∑ d, A d z (prior d n (Q z) Z) :=
    (hread z (hko hz)).2 (U₀ n (Q z)) (U n z) (hg n z hz) (plus Z)
  have full (n : ℕ) (z : E4) (hz : z ∈ K) :
      Tendsto (fun m => entry n z (W n m)) atTop (𝓝 (L n z)) := by
    have he : (fun m => entry n z (W n m)) =
        fun m => ∑ d, A d z (prior d n (Q z) (W n m)) :=
      funext fun m => project n z hz (W n m)
    rw [he]
    unfold L
    refine tendsto_finsetSum Finset.univ fun d _ => ?_
    exact ((A d z).continuous.tendsto (total d n (Q z))).comp
      (hW d n (Q z) (interior_subset (hmap hz)))
  have eqL (n : ℕ) : EqOn (L₀ n) (L n) K := fun z hz => (full n z hz).limUnder_eq
  have single (n h : ℕ) (z : E4) (hz : z ∈ K) :
      Tendsto (fun m => row n h m z) atTop (𝓝 (u n h z)) := by
    have he : (fun m => row n h m z) =
        fun m => ∑ d, A d z (atom d n h m (Q z)) := by
      funext m
      change weight h (proj j (β z)) • entry n z (Y n m h) = _
      rw [project n z hz, Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      change _ = A d z (weight h (proj i (α (H.symm z))) • prior d n (Q z) (Y n m h))
      have hproj' : proj i (α (H.symm z)) = proj j (β z) := (hread z (hko hz)).1
      rw [hproj', map_smul]
    rw [he]
    unfold u
    refine tendsto_finsetSum Finset.univ fun d _ => ?_
    exact ((A d z).continuous.tendsto (f d n h (Q z))).comp
      (hatom d n h (Q z) (interior_subset (hmap hz)))
  have himage : Q '' K ⊆ interior K₀ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hmap hx
  have restrictBound {R : ℝ} {v : E4 → V} (hv : control (interior K₀) R v) :
      control (Q '' K) R v := by
    refine ⟨fun x hx => hv.1 x (himage hx), fun x hx y hy =>
      hv.2.1 x (himage hx) y (himage hy), ?_⟩
    intro hstep
    obtain ⟨hd, hi⟩ := hv.2.2 hstep
    exact ⟨fun x hx => hd x (himage hx), fun x hx y hy => hi x (himage hx) y (himage hy)⟩
  obtain ⟨D', B', hb, hd, hsum, hu, hw, hseries⟩ :=
    a_smooth_finite_change_of_each_local_observation_preserves_the_summable_first_derivative_budget_and_the_actual_value
      D K hD hk hc hko Q A hq ha p step hp hp1 c f R B
      (fun i => ⟨hB i, hR i, hsum₀ i, fun n h => restrictBound (hf i n h),
        fun n => restrictBound (hL i n)⟩)
  have transfer {R : ℝ} {v g : E4 → V} (he : EqOn v g K)
      (hg : control (interior K) R g) : control (interior K) R v := by
    have germ (x : E4) (hx : x ∈ interior K) : v =ᶠ[𝓝 x] g :=
      Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hx) fun _ h => he h
    have deriv (x : E4) (hx : x ∈ interior K) : fderiv ℝ v x = fderiv ℝ g x :=
      (germ x hx).fderiv_eq
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [he (interior_subset hx)]
      exact hg.1 x hx
    · intro x hx y hy'
      rw [he (interior_subset hx), he (interior_subset hy')]
      exact hg.2.1 x hx y hy'
    intro hstep
    obtain ⟨hpt, hinc⟩ := hg.2.2 hstep
    constructor
    · intro x hx
      rw [deriv x hx]
      exact ⟨(hpt x hx).1.congr_of_eventuallyEq (germ x hx), (hpt x hx).2⟩
    intro x hx y hy'
    rw [deriv x hx, deriv y hy']
    exact hinc x hx y hy'
  have htotal (n : ℕ) : control (interior K) B' (L₀ n) := transfer (eqL n) (hw n)
  refine ⟨?_, ⟨B', hb, htotal⟩, ?_⟩
  · intro n z hz
    rw [eqL n hz]
    exact full n z hz
  intro heq hstep hhigh
  subst p
  have toCtl {M : ℝ} {g : E4 → V} (h : control (interior K) M g) :
      ctl (interior K) M g := ⟨h.1, h.2.1, h.2.2 hstep⟩
  refine ⟨⟨B', hb, fun n => toCtl (htotal n)⟩, u, D', c, hd, hsum,
    fun n h => toCtl (hu n h), ?_, ?_⟩
  · intro n x hx
    exact (eqL n (interior_subset hx)).trans (hseries n x (interior_subset hx)).tsum_eq.symm
  intro h z hz
  obtain ⟨r, C₁, hr, _, hlocal⟩ := hhigh h z hz
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have small : Metric.ball z (min r ρ) ⊆ Metric.ball z r :=
    Metric.ball_subset_ball (min_le_left _ _)
  have inside : Metric.ball z (min r ρ) ⊆ K :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans (hball.trans interior_subset)
  refine translated_estimate_of_local_representatives (fun n => u n h) z (min r ρ) C₁
    (lt_min hr hρ) ?_
  intro n
  obtain ⟨g, hlim, hthird⟩ := hlocal n
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    exact tendsto_nhds_unique (single n h x (inside hx)) (hlim x (small hx))
  intro x hx y hy a v hv hxa hya hxv hyv hxva hyva
  exact hthird x (small hx) y (small hy) a v hv (small hxa) (small hya)
    (small hxv) (small hyv) (small hxva) (small hyva)

end KnotHolonomy.ProofExecution20261113.OriginalEveryTimedSeriesAndItsFinalTranslatedBoundsReturnAtOnceToTheActualMovingGauge
