import KnotHolonomy.ProofExecution20261113.OriginalOneRegularBallHasAllFourVanishingGradientTraceTests
import KnotHolonomy.ProofExecution20261113.OriginalOnlyTheSameFourScalarIntegralsForceThePhysicalProjectionToVanish
import KnotHolonomy.ProofExecution20261113.OriginalTheVerySameResidualCoreReadsThePhysicalTwoFormOnTheFrame
import KnotHolonomy.ProofExecution20261113.OriginalOneMinimumCorrectionSatisfiesAllThePhysicalChartEquations

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 48000000

open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace Matrix

local notation "b₀" => EuclideanSpace.basisFun (Fin 4) ℝ
local notation "fst₆" => ASDGeometry.pairFirst
local notation "snd₆" => ASDGeometry.pairSecond
local notation "TwoForm₄" => Model 4 [⋀^Fin 2]→L[ℝ] ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalFourActualGradientTestsKillTheChosenChartResidual

universe u

-- Evaluate the derivative at a fixed vector. The frame used for the
-- direction of differentiation is chosen only after this calculation.
private theorem eval_derivative
    (Y : Model 4 → Model 4 →L[ℝ] ℝ) (w : Model 4)
    (hY : DifferentiableAt ℝ Y w) (v a : Model 4) :
    fderiv ℝ (fun z => Y z v) w a = fderiv ℝ Y w a v := by
  let L : (Model 4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hd : HasFDerivAt (fun z => Y z v) (L.comp (fderiv ℝ Y w)) w :=
    L.hasFDerivAt.comp w hY.hasFDerivAt
  exact congrArg (fun T : Model 4 →L[ℝ] ℝ => T a) hd.fderiv

private theorem reverse_slots
    (T : TwoForm₄) (x y : Model 4) :
    T ![y,x] = -T ![x,y] := by
  have hs : (![x,y] : Fin 2 → Model 4) ∘ Equiv.swap 0 1 = ![y,x] := by
    funext i
    fin_cases i <;> rfl
  rw [← hs]
  exact T.map_swap (v := ![x,y]) (i := 0) (j := 1) (by decide)

private def six (e : Fin 4 → Model 4) (T : TwoForm₄) :
    EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 (fun i : Fin 6 => T ![e (fst₆ i),e (snd₆ i)])

private theorem six_of_zero
    (e : Fin 4 → Model 4) (T : TwoForm₄) (h : T = 0) :
    six e T = 0 := by
  rw [h]
  ext i
  rfl

private theorem six_of_multiple
    (e : Fin 4 → Model 4) (Γ β : TwoForm₄) (r : ℝ) (h : Γ = r • β) :
    six e Γ = r • six e β := by
  rw [h]
  ext i
  rfl

-- At one physical point all four traces use the same multiplied
-- two-form. Keep its full skew array until the six-slot restriction.
private theorem frame_witnesses
    (e : Fin 4 → Model 4) (j : Model 4 →L[ℝ] Model 4)
    (Y : Model 4 → Model 4 →L[ℝ] ℝ) (w : Model 4)
    (α : Model 4 →L[ℝ] ℝ) (A β γ Γ : TwoForm₄) (r : ℝ)
    (t : Model 4) (D H : Fin 4 → Model 4)
    (hY : DifferentiableAt ℝ Y w)
    (hα : ∀ v, Y w (j v) = α v)
    (hD : ∀ i l, D i l = j (e l) i)
    (hΓ : Γ = r • β)
    (hH : ∀ i l : Fin 4, H i l = Y w (b₀ i) * t l -
      ∑ k : Fin 4, fderiv ℝ (fun z => Y z (b₀ i)) w (j (e k)) * Γ ![e k,e l])
    (hA : ∀ u v, A ![u,v] = r *
      (fderiv ℝ Y w (j u) (j v) - fderiv ℝ Y w (j v) (j u) + γ ![u,v])) :
    ∃ (F : Fin 4 → Model 4) (L : Model 4 →L[ℝ] ℝ)
        (d : Fin 4 → Model 4 →L[ℝ] ℝ) (B : Fin 4 → Fin 4 → ℝ) (χ : ℝ),
      (∀ i, α (e i) = L (F i)) ∧
      (∀ i l, D i l = F l i) ∧
      (∀ k l, B k l = - B l k) ∧
      (∀ i l, H i l = L (b₀ i) * t l - ∑ k, d k (b₀ i) * B k l) ∧
      (∀ i, six e Γ i = B (fst₆ i) (snd₆ i)) ∧
      six e Γ = χ • six e β ∧
      (∀ i, six e A i = χ * (d (fst₆ i) (F (snd₆ i)) -
        d (snd₆ i) (F (fst₆ i)) + six e γ i)) := by
  let F := fun k => j (e k)
  let d := fun k => fderiv ℝ Y w (F k)
  let B := fun k l => Γ ![e k,e l]
  have hskew (k l : Fin 4) : B k l = - B l k :=
    reverse_slots Γ (e l) (e k)
  have htrace (i l : Fin 4) :
      H i l = Y w (b₀ i) * t l - ∑ k, d k (b₀ i) * B k l := by
    rw [hH i l]
    refine congrArg (fun s : ℝ => Y w (b₀ i) * t l - s) ?_
    refine Finset.sum_congr rfl ?_
    intro k _
    exact congrArg (fun a : ℝ => a * B k l)
      (eval_derivative Y w hY (b₀ i) (F k))
  refine ⟨F, Y w, d, B, r, ?_, hD, hskew, htrace, ?_, six_of_multiple e Γ β r hΓ, ?_⟩
  · exact fun i => (hα (e i)).symm
  · exact fun _ => rfl
  · exact fun i => hA (e (fst₆ i)) (e (snd₆ i))

-- A point in the image of the support must be in the source and
-- must have its own chart value in the chosen closed ball.
private theorem outside_image
    {P : Type u} (c : PartialEquiv P (Model 4)) (K : Set (Model 4))
    (χ : Model 4 → ℝ) (hs : tsupport χ ⊆ K) (ht : K ⊆ c.target)
    (q : P) (hoff : q ∉ c.source ∨ c q ∉ K) :
    q ∉ c.symm '' tsupport χ := by
  rintro ⟨w, hw, rfl⟩
  have hwK := hs hw
  have hwT := ht hwK
  rcases hoff with h | h
  · exact h (c.map_target hwT)
  · rw [c.right_inv hwT] at h
    exact h hwK

-- The two scalar pairings are tested on representatives. Integrability
-- comes from the corresponding L² classes for the very same core.
private theorem actual_pairings
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    (f : P → EuclideanSpace ℝ (Fin 6)) (y : P → Model 4)
    (a : P → Model 4) (t : P → Model 4)
    (g b : P → EuclideanSpace ℝ (Fin 6))
    (hf : f =ᵐ[μ] g) (hy : ∀ᵐ q ∂μ, ∀ i, a q i = y q i)
    (hi : Integrable (fun q => ⟪y q, t q⟫_ℝ) μ ∧
      Integrable (fun q => ⟪f q, b q⟫_ℝ) μ) :
    Integrable (fun q => ⟪a q, t q⟫_ℝ) μ ∧
      Integrable (fun q => ⟪g q, b q⟫_ℝ) μ := by
  constructor
  · apply hi.1.congr
    filter_upwards [hy] with q hq
    have heq : y q = a q := by
      ext i
      exact (hq i).symm
    exact congrArg (fun v : Model 4 => ⟪v, t q⟫_ℝ) heq
  · apply hi.2.congr
    filter_upwards [hf] with q hq
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 6) => ⟪v, b q⟫_ℝ) hq

theorem four_actual_gradient_tests_kill_the_chosen_chart_residual :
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
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let _H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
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
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j := fun q : P => mfderiv (𝓡 4) (𝓡 4) c q;
    let E : ∀ w : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm w) :=
      fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (γ : F),
    let Y := fun w : Model 4 => (α (c.symm w)).comp (E w);
    let g' := fun w : Model 4 => (γ (c.symm w)).compContinuousLinearMap (E w);
    ∀ (f : H₂) (y : H₁),
    ContDiffOn ℝ ∞ Y c.target → ContDiffOn ℝ ∞ g' c.target →
    ((fun q => f q) =ᵐ[μ] readZero γ) →
    (∀ᵐ q ∂μ, ∀ i, α q (e q i) = y q i) →
    (∀ β : Core,
      (∫ q, ⟪(WithLp.toLp 2 (fun i : Fin 4 => α q (e q i)) : V₁), traceRead β q⟫_ℝ ∂μ) =
        -(∫ q, ⟪readZero γ q, readZero β.val q⟫_ℝ ∂μ)) →
    ∃ (A : F) (β : Core),
      (∀ u v : TangentSpace (𝓡 4) p,
        A p ![u,v] = fderiv ℝ Y (c p) (j p u) (j p v) -
          fderiv ℝ Y (c p) (j p v) (j p u) + γ p ![u,v]) ∧
      (∀ q, β.val q = (1 / 2 : ℝ) • (A q + hodge A q)) ∧
      (∀ᵐ q ∂μ, readZero β.val q = 0) := by
  classical
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ _H₃ H₁ F ε e Dref tensor hodge readZero readOne Core
    hFrames traceRead p c j E α γ Y g' f y hY hg hf hy htest

  -- Choose the ball and its four probes before the core. This permits
  -- the cutoff supplied by the probes to enter the residual itself.
  have hp : p ∈ c.source := mem_extChartAt_source (I := 𝓡 4) p
  have hz : c p ∈ c.target := c.map_source hp
  obtain ⟨R, _, hsub, χ, D, hχ, hc, hs, hone, hD, htests⟩ :=
    OriginalOneRegularBallHasAllFourVanishingGradientTraceTests.one_regular_ball_has_all_four_vanishing_gradient_trace_tests
      S hS hFrames p (c p) hz
  let ball := Metric.closedBall (c p) (R / 2)
  have ht : tsupport χ ⊆ c.target := hs.trans hsub
  obtain ⟨A, β, hout, hA, hproject, _, hβ, hα⟩ :=
    OriginalTheVerySameResidualCoreReadsThePhysicalTwoFormOnTheFrame.the_very_same_residual_core_reads_the_physical_two_form_on_the_frame
      S hS hFrames p α γ χ hχ hc ht hY hg
  refine ⟨A, β, ?_, hproject, ?_⟩
  · intro u v
    rw [hA p hp u v, hone, one_mul]

  -- Apply the common probe identity to the actual projected residual.
  let Yᵢ := fun (i : Fin 4) (w : Model 4) => Y w (b₀ i)
  have hYi : ∀ i, ContDiffOn ℝ ∞ (Yᵢ i) c.target := by
    intro i
    have hconst : ContDiffOn ℝ ∞ (fun _ : Model 4 => b₀ i) c.target :=
      contDiffOn_const
    exact hY.clm_apply hconst
  obtain ⟨Γ, H, hΓ, _, htrace, hoff, hgrad⟩ := htests Yᵢ hYi β
  let a := fun q : P => (WithLp.toLp 2 (fun i : Fin 4 => α q (e q i)) : V₁)
  let t := traceRead Γ
  let rows := fun i => traceRead (H i)

  -- Only the integrability statement for arbitrary f, y and Γ is
  -- needed here. No choice of a right inverse is used in the pairing.
  have hi :
      Integrable (fun q => ⟪y q, t q⟫_ℝ) μ ∧
      Integrable (fun q => ⟪f q, readZero Γ.val q⟫_ℝ) μ := by
    obtain ⟨_star, _, _, _, _, _, _, _,
      _Jplus, _δ, _Pplus, _Gplus, _J, _proj, _c, _solve, _correct, hfields⟩ :=
      OriginalOneMinimumCorrectionSatisfiesAllThePhysicalChartEquations.one_minimum_correction_satisfies_all_the_physical_chart_equations
        S hS hFrames
    -- Extract the integrability field without eliminating the other
    -- thirty-one conjuncts by separate cases in this dependent context.
    have h₁₀ := hfields.2.2.2.2.2.2.2.2.2.2
    have h₂₀ := h₁₀.2.2.2.2.2.2.2.2.2.2
    have h₃₀ := h₂₀.2.2.2.2.2.2.2.2.2.2
    have hInt := h₃₀.2.1
    exact hInt f y Γ
  obtain ⟨hint₁, hint₂⟩ :=
    actual_pairings μ (fun q => f q) (fun q => y q) a t
      (readZero γ) (readZero Γ.val) hf hy hi

  have hopen : IsOpen c.target := isOpen_extChartAt_target (I := 𝓡 4) p
  have hsign (q : P) : ε q = 1 ∨ ε q = -1 := by
    unfold ε
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine OriginalOnlyTheSameFourScalarIntegralsForceThePhysicalProjectionToVanish.only_the_same_four_scalar_integrals_force_the_physical_projection_to_vanish
    P μ a t D rows (readZero A) (readZero β.val) (readZero γ) (readZero Γ.val)
    ε ?_ hint₁ hint₂ (htest Γ) hgrad
  filter_upwards [hβ] with q hq
  refine ⟨hsign q, hq, ?_⟩
  by_cases h : q ∈ c.source ∧ c q ∈ ball
  · right
    have hw : c q ∈ c.target := hsub h.2
    have hd : DifferentiableAt ℝ Y (c q) :=
      (hY.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp)
    have hscale : Γ.val q = χ (c q) • β.val q := by
      rw [hΓ q, ite_eq_left h.1]
    -- Use the gradient from the probe directly. Its chart derivative
    -- already takes values in the model, with the same physical frame.
    have htraceRow (i l : Fin 4) :
        rows i q l = Y (c q) (b₀ i) * t q l -
          ∑ k : Fin 4, fderiv ℝ (Yᵢ i) (c q) (j q (e q k)) *
            Γ.val q ![e q k,e q l] :=
      htrace q h.1 h.2 i l
    exact frame_witnesses (e q) (j q) Y (c q) (α q)
      (A q) (β.val q) (γ q) (Γ.val q) (χ (c q))
      (t q) (fun i => D i q) (fun i => rows i q)
      hd (hα q h.1) (fun i l => hD i q h.1 h.2 l) hscale htraceRow (hA q h.1)
  · left
    have hor : q ∉ c.source ∨ c q ∉ ball := by
      by_cases hsrc : q ∈ c.source
      · exact Or.inr (fun hb => h ⟨hsrc, hb⟩)
      · exact Or.inl hsrc
    obtain ⟨hzΓ, hzt, hzH⟩ := hoff q hor
    have hzA : A q = 0 :=
      hout q (outside_image c ball χ hs hsub q hor)
    have hrA : readZero A q = 0 :=
      six_of_zero (e q) (A q) hzA
    have hrΓ : readZero Γ.val q = 0 :=
      six_of_zero (e q) (Γ.val q) hzΓ
    exact ⟨hrA, hrΓ, hzt, hzH⟩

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
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let _H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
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
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j := fun q : P => mfderiv (𝓡 4) (𝓡 4) c q;
    let E : ∀ w : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm w) :=
      fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (γ : F),
    let Y := fun w : Model 4 => (α (c.symm w)).comp (E w);
    let g' := fun w : Model 4 => (γ (c.symm w)).compContinuousLinearMap (E w);
    ∀ (f : H₂) (y : H₁),
    ContDiffOn ℝ ∞ Y c.target → ContDiffOn ℝ ∞ g' c.target →
    ((fun q => f q) =ᵐ[μ] readZero γ) →
    (∀ᵐ q ∂μ, ∀ i, α q (e q i) = y q i) →
    (∀ β : Core,
      (∫ q, ⟪(WithLp.toLp 2 (fun i : Fin 4 => α q (e q i)) : V₁), traceRead β q⟫_ℝ ∂μ) =
        -(∫ q, ⟪readZero γ q, readZero β.val q⟫_ℝ ∂μ)) →
    ∃ (A : F) (β : Core),
      (∀ u v : TangentSpace (𝓡 4) p,
        A p ![u,v] = fderiv ℝ Y (c p) (j p u) (j p v) -
          fderiv ℝ Y (c p) (j p v) (j p u) + γ p ![u,v]) ∧
      (∀ q, β.val q = (1 / 2 : ℝ) • (A q + hodge A q)) ∧
      (∀ᵐ q ∂μ, readZero β.val q = 0) := four_actual_gradient_tests_kill_the_chosen_chart_residual.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFourActualGradientTestsKillTheChosenChartResidual
