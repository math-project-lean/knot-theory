import KnotHolonomy.ProofExecution20261113.OriginalEndConeHasItsActualFiniteRegularAndAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalEndPlateauSetsHaveTheirActualGraphCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalEndAxisPlateauControlsItsActualRestrictedPhysicalJet
import KnotHolonomy.ProofExecution20261113.OriginalEndRegularPlateauControlsItsActualPhysicalJetEnergy
import KnotHolonomy.ProofExecution20261113.OriginalEndScalarCutoffHasItsActualSpatialGraphRows

noncomputable section

open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.FullContracts20261013

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalEndFiniteCoverGivesItsActualScalarJetGraphEstimate

open OriginalEndConeHasItsActualFiniteRegularAndAxisCover
  (axisRegion axisPlateauRegion axisCoordinateRegion regularDomain)
open private rowsCLM rowsCLM_eq from
  KnotHolonomy.ProofExecution20261113.OriginalEndScalarCutoffHasItsActualSpatialGraphRows

set_option linter.unusedVariables false in
def ExpectedWholeB2389 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n →
    ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let L := EuclideanSpace ℝ (Fin 3)
    let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let H := Lp L 2 μ
    let H₁ := Lp V 2 μ
    let W := H × Lp ℝ 2 μ
    let E := ℝ × E2
    let F := ∀ q : P, TangentSpace (𝓡 3) q →L[ℝ] ℝ
    let T := fun (a : F) (q : P) =>
      ContinuousMultilinearMap.ofSubsingleton ℝ
        (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
    let Φ := fun (s : Circle) (x : E) =>
      tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
    let R := fun (c : CompatibleCover.deckSubgroup n) (x : E) =>
      (x.1, CompatibleCover.normalRotation c.val x.2)
    let liftOnAxis := fun (a : F) =>
      ∀ s : Circle,
        ∃ r : ℝ, 0 < r ∧ r ≤ tubeRadius K ∧
          let U : Set E := Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) r
          ∃ α : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ α U ∧
            (∀ c x, x ∈ U → ∀ v : E, α (R c x) (R c v) = α x v) ∧
            ∀ x ∈ U, x.2 ≠ 0 →
              ∃ hx : Φ s x ∉ range K, ∀ v : E,
                let q : P := ⟨Φ s x,hx⟩
                α x v = a q
                  ((mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse
                    (mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x
                      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))
    let readZero := fun (a : F) (q : P) => (WithLp.toLp 2 (fun i => a q (e q i)) : L)
    let readJet := fun (a : F) (q : P) =>
      (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        CovariantSobolev.jetAt ℝ g Dref (T a) 1 q ![e q ij.1,e q ij.2]) : V)
    let Core := {a : F // CovariantSobolev.SmoothTensor ℝ (T a) ∧ liftOnAxis a ∧
      MemLp (readZero a) 2 μ ∧ MemLp (readJet a) 2 μ}
    let rows := fun j : V => (WithLp.toLp 2
      ((WithLp.toLp 2 (![j (1,2) - j (2,1), j (2,0) - j (0,2), j (0,1) - j (1,0)] :
        Fin 3 → ℝ) : L), -(∑ i : Fin 3, j (i,i))) : WithLp 2 (L × ℝ))
    ∃ C : ℝ, 0 < C ∧ ∀ a : Core,
      MemLp (fun q => rows (readJet a.val q)) 2 μ ∧
      Real.sqrt (∫ q, ‖readJet a.val q‖ ^ 2 ∂μ) ≤ C *
        (Real.sqrt (∫ q, ‖rows (readJet a.val q)‖ ^ 2 ∂μ) +
          Real.sqrt (∫ q, ‖readZero a.val q‖ ^ 2 ∂μ))

private theorem set_sqrt_le_whole {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) (hnonneg : ∀ x, 0 ≤ f x) (U : Set X) :
    Real.sqrt (∫ x in U, f x ∂μ) ≤ Real.sqrt (∫ x, f x ∂μ) :=
  Real.sqrt_le_sqrt (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hnonneg) hf)

private theorem finite_cover_integral_bound
    {X I J : Type*} [MeasurableSpace X] [Fintype I] [Fintype J]
    (μ : Measure X) (U : I → Set X) (V : J → Set X)
    (hU : ∀ i, MeasurableSet (U i)) (hV : ∀ j, MeasurableSet (V j))
    (hCover : ∀ x, (∃ i, x ∈ U i) ∨ (∃ j, x ∈ V j))
    (f : X → ℝ) (hf : Integrable f μ) (hNonneg : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂μ) ≤ (∑ i, ∫ x in U i, f x ∂μ) + (∑ j, ∫ x in V j, f x ∂μ) := by
  classical
  let a (x : X) := ∑ i, (U i).indicator f x
  let b (x : X) := ∑ j, (V j).indicator f x
  have ha : Integrable a μ :=
    integrable_finsetSum Finset.univ (fun i _ => hf.indicator (hU i))
  have hb : Integrable b μ :=
    integrable_finsetSum Finset.univ (fun j _ => hf.indicator (hV j))
  have hPosA (i : I) (x : X) : 0 ≤ (U i).indicator f x := indicator_nonneg (fun x _ => hNonneg x) x
  have hPosB (j : J) (x : X) : 0 ≤ (V j).indicator f x := indicator_nonneg (fun x _ => hNonneg x) x
  have hPoint (x : X) : f x ≤ a x + b x := by
    rcases hCover x with ⟨i, hi⟩ | ⟨j, hj⟩
    · have h : (U i).indicator f x ≤ a x :=
        Finset.single_le_sum (f := fun i => (U i).indicator f x)
          (fun i _ => hPosA i x) (Finset.mem_univ i)
      rw [indicator_of_mem hi] at h
      exact h.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => hPosB j x)))
    · have h : (V j).indicator f x ≤ b x :=
        Finset.single_le_sum (f := fun j => (V j).indicator f x)
          (fun j _ => hPosB j x) (Finset.mem_univ j)
      rw [indicator_of_mem hj] at h
      exact h.trans (le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => hPosA i x)))
  calc
    (∫ x, f x ∂μ) ≤ ∫ x, a x + b x ∂μ := integral_mono hf (ha.add hb) hPoint
    _ = (∑ i, ∫ x in U i, f x ∂μ) + (∑ j, ∫ x in V j, f x ∂μ) := by
      rw [integral_add ha hb]
      congr 1
      · rw [show a = fun x => ∑ i, (U i).indicator f x from rfl,
          integral_finsetSum _ (fun i _ => hf.indicator (hU i))]
        exact Finset.sum_congr rfl (fun i _ => integral_indicator (hU i))
      · rw [show b = fun x => ∑ j, (V j).indicator f x from rfl,
          integral_finsetSum _ (fun j _ => hf.indicator (hV j))]
        exact Finset.sum_congr rfl (fun j _ => integral_indicator (hV j))

private theorem finite_cover_sqrt_bound
    {X I J : Type*} [MeasurableSpace X] [Fintype I] [Fintype J]
    (μ : Measure X) (U : I → Set X) (V : J → Set X)
    (hU : ∀ i, MeasurableSet (U i)) (hV : ∀ j, MeasurableSet (V j))
    (hCover : ∀ x, (∃ i, x ∈ U i) ∨ (∃ j, x ∈ V j))
    (f : X → ℝ) (hf : Integrable f μ) (hNonneg : ∀ x, 0 ≤ f x)
    (A : I → ℝ) (B : J → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ i, Real.sqrt (∫ x in U i, f x ∂μ) ≤ A i * r)
    (hb : ∀ j, Real.sqrt (∫ x in V j, f x ∂μ) ≤ B j * r) :
    Real.sqrt (∫ x, f x ∂μ) ≤ Real.sqrt ((∑ i, A i ^ 2) + (∑ j, B j ^ 2)) * r := by
  classical
  have hSq (O : Set X) {c : ℝ} (h : Real.sqrt (∫ x in O, f x ∂μ) ≤ c * r) :
      (∫ x in O, f x ∂μ) ≤ (c * r) ^ 2 := by
    have h0 : 0 ≤ ∫ x in O, f x ∂μ := integral_nonneg hNonneg
    simpa only [Real.sq_sqrt h0] using pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have hFactor : 0 ≤ (∑ i, A i ^ 2) + (∑ j, B j ^ 2) :=
    add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  calc
    Real.sqrt (∫ x, f x ∂μ) ≤
        Real.sqrt ((∑ i, (A i * r) ^ 2) + (∑ j, (B j * r) ^ 2)) := by
      apply Real.sqrt_le_sqrt
      exact (finite_cover_integral_bound μ U V hU hV hCover f hf hNonneg).trans
        (add_le_add (Finset.sum_le_sum (fun i _ => hSq (U i) (ha i)))
          (Finset.sum_le_sum (fun j _ => hSq (V j) (hb j))))
    _ = Real.sqrt ((∑ i, A i ^ 2) + (∑ j, B j ^ 2)) * r := by
      simp only [mul_pow, ← Finset.sum_mul, ← add_mul, Real.sqrt_mul hFactor, Real.sqrt_sq hr]

/-- The original finite regular and axis cover controls the global first jet of every
element of the original smooth scalar core with constants fixed by the cover. -/
theorem the_same_original_end_finite_cover_gives_its_actual_scalar_jet_graph_estimate :
    ExpectedWholeB2389 := by
  classical
  intro K n hnpos hn P μ g e Dref L V _H _H₁ _W E F T Φ R liftOnAxis readZero readJet Core rows
  let radius := innerRadius K
  have hRadius : 0 < radius := innerRadius_pos K
  have hInner : radius ≤ innerRadius K := le_rfl
  obtain ⟨A, Q, chart, _, hAxis, _, _, hRegular, hCover⟩ :=
    OriginalEndConeHasItsActualFiniteRegularAndAxisCover.the_same_original_end_cone_has_its_actual_finite_regular_and_axis_cover
      K n hnpos hn radius hRadius hInner
  let U (c : A) : Set P := axisRegion K (radius / 2) c.val
  let V₀ (q : Q) : Set P := regularDomain q.val (chart q.val).L ((chart q.val).r / 2)
  have hUMeas (c : A) : MeasurableSet (U c) := (hAxis c.val c.property).2.2.1
  have hVMeas (q : Q) : MeasurableSet (V₀ q) := (hRegular q.val q.property).2.2.1
  have hCoverActual (p : P) : (∃ c : A, p ∈ U c) ∨ (∃ q : Q, p ∈ V₀ q) := by
    have hp : p ∈ (Set.univ : Set P) := mem_univ p
    rw [← hCover] at hp
    rcases hp with hp | hp
    · obtain ⟨c, hc, hp⟩ := mem_iUnion₂.mp hp
      exact Or.inl ⟨⟨c,hc⟩,hp⟩
    · obtain ⟨q, hq, hp⟩ := mem_iUnion₂.mp hp
      exact Or.inr ⟨⟨q,hq⟩,hp⟩
  have hCutoffs (c : A) :
      ∃ (χ : L → ℝ) (dMax : ℝ),
        ContDiff ℝ ∞ χ ∧ IsCompact (tsupport χ) ∧
        tsupport χ ⊆ tubeArclengthSpatialRegion K c.val radius ∧
        (∀ x ∉ tsupport χ, χ x = 0) ∧
        (∀ x ∈ axisCoordinateRegion K (radius / 2) c.val, χ x = 1) ∧
        0 ≤ dMax ∧ (∀ x, |χ x| ≤ 1 ∧ ‖fderiv ℝ χ x‖ ≤ dMax) := by
    obtain ⟨_, _, _, _, _, _, hComp, hSub, _⟩ := hAxis c.val c.property
    obtain ⟨χ, d, hSmooth, hSupport, _, hWithin, hZero, hOne, _, _, _, _, hNonneg, hBound⟩ :=
      (OriginalEndPlateauSetsHaveTheirActualGraphCutoffs.the_same_original_axis_plateau_has_its_actual_graph_cutoff
        K c.val radius).2.2 (axisCoordinateRegion K (radius / 2) c.val) hComp hSub
    exact ⟨χ,d,hSmooth,hSupport,hWithin,hZero,hOne,hNonneg,hBound⟩
  choose χ d hχ hχComp hχWithin hχZero hχOne hd hχBound using hCutoffs
  let readGraph : F → P → WithLp 2 (L × ℝ) := fun a p => rows (readJet a p)
  have hReg (q : Q) : ∃ Cstar : ℝ, 0 < Cstar ∧ ∀ a : Core,
      Real.sqrt (∫ p in V₀ q, ‖readJet a.val p‖ ^ 2 ∂μ) ≤ Cstar *
        (Real.sqrt (∫ p, ‖readGraph a.val p‖ ^ 2 ∂μ) +
          Real.sqrt (∫ p, ‖readZero a.val p‖ ^ 2 ∂μ)) := by
    obtain ⟨_, hOpen, _, _, hCompact, hSubset⟩ := hRegular q.val q.property
    obtain ⟨Cstar, hC, hEstimate⟩ :=
      OriginalEndRegularPlateauControlsItsActualPhysicalJetEnergy.the_same_original_end_regular_plateau_controls_its_actual_physical_jet_energy
        K n hnpos hn q.val (chart q.val) hOpen hCompact hSubset
    exact ⟨Cstar,hC,fun a => (hEstimate a.val a.property.1 a.property.2.2.1 a.property.2.2.2).2⟩
  choose Cstar _hCstar hRegEstimate using hReg
  let axisConstant (c : A) := 1 + 4 * d c
  let C : ℝ := 1 + Real.sqrt ((∑ c : A, axisConstant c ^ 2) + (∑ q : Q, Cstar q ^ 2))
  refine ⟨C, add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _), ?_⟩
  intro a
  have hZero : MemLp (readZero a.val) 2 μ := a.property.2.2.1
  have hJet : MemLp (readJet a.val) 2 μ := a.property.2.2.2
  have hGraphEq : readGraph a.val = rowsCLM ∘ readJet a.val := by
    funext q
    exact (rowsCLM_eq (readJet a.val q)).symm
  have hGraph : MemLp (readGraph a.val) 2 μ := by
    rw [hGraphEq]
    exact rowsCLM.comp_memLp' hJet
  let graphNorm := Real.sqrt (∫ p, ‖readGraph a.val p‖ ^ 2 ∂μ)
  let zeroNorm := Real.sqrt (∫ p, ‖readZero a.val p‖ ^ 2 ∂μ)
  let rhs := graphNorm + zeroNorm
  have hGraphNonneg : 0 ≤ graphNorm := Real.sqrt_nonneg _
  have hZeroNonneg : 0 ≤ zeroNorm := Real.sqrt_nonneg _
  have hrhs : 0 ≤ rhs := add_nonneg hGraphNonneg hZeroNonneg
  have hAxisEstimate (c : A) :
      Real.sqrt (∫ p in U c, ‖readJet a.val p‖ ^ 2 ∂μ) ≤ axisConstant c * rhs := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hEstimate⟩ :=
      OriginalEndAxisPlateauControlsItsActualRestrictedPhysicalJet.the_same_original_end_axis_plateau_controls_its_actual_restricted_physical_jet
        K n hnpos hn a.val a.property.1 a.property.2.1 hZero hJet c.val radius hRadius hInner
    let big := axisPlateauRegion K radius c.val
    have hLocal := hEstimate (χ c) (tsupport (χ c)) 1 (d c)
      (hχ c) (hχComp c) (hχWithin c) (hχZero c) zero_le_one (hd c)
      (fun x _ => hχBound c x) (hχOne c)
    have hGraphRestr : Real.sqrt (∫ p in big, ‖readGraph a.val p‖ ^ 2 ∂μ) ≤ graphNorm :=
      set_sqrt_le_whole (hGraph.integrable_norm_pow (by decide)) (fun _ => sq_nonneg _) big
    have hZeroRestr : Real.sqrt (∫ p in big, ‖readZero a.val p‖ ^ 2 ∂μ) ≤ zeroNorm :=
      set_sqrt_le_whole (hZero.integrable_norm_pow (by decide)) (fun _ => sq_nonneg _) big
    calc
      _ ≤ Real.sqrt (∫ p in big, ‖readGraph a.val p‖ ^ 2 ∂μ) +
          4 * d c * Real.sqrt (∫ p in big, ‖readZero a.val p‖ ^ 2 ∂μ) := by
        simpa only [one_mul] using hLocal
      _ ≤ graphNorm + 4 * d c * zeroNorm :=
        add_le_add hGraphRestr (mul_le_mul_of_nonneg_left hZeroRestr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hd c)))
      _ ≤ rhs + (4 * d c) * rhs :=
        add_le_add (le_add_of_nonneg_right hZeroNonneg)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hGraphNonneg)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hd c)))
      _ = axisConstant c * rhs := by
        change rhs + (4 * d c) * rhs = (1 + 4 * d c) * rhs
        rw [add_mul, one_mul]
  let jetEnergy (p : P) : ℝ := ‖readJet a.val p‖ ^ 2
  have hJetEnergy : Integrable jetEnergy μ := MemLp.integrable_norm_pow (p := 2) hJet (by decide)
  have hRegLocal (q : Q) :
      Real.sqrt (∫ p in V₀ q, jetEnergy p ∂μ) ≤ Cstar q * rhs := hRegEstimate q a
  have hWhole :
      Real.sqrt (∫ p, jetEnergy p ∂μ) ≤
        Real.sqrt ((∑ c : A, axisConstant c ^ 2) + (∑ q : Q, Cstar q ^ 2)) * rhs :=
    @finite_cover_sqrt_bound P A Q _ _ _ μ U V₀ hUMeas hVMeas hCoverActual
      jetEnergy hJetEnergy (fun p => sq_nonneg ‖readJet a.val p‖)
      axisConstant Cstar rhs hrhs hAxisEstimate hRegLocal
  have hBound :
      Real.sqrt ((∑ c : A, axisConstant c ^ 2) + (∑ q : Q, Cstar q ^ 2)) * rhs ≤ C * rhs :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hrhs
  change MemLp (readGraph a.val) 2 μ ∧ Real.sqrt (∫ p, ‖readJet a.val p‖ ^ 2 ∂μ) ≤ C * rhs
  exact ⟨hGraph, hWhole.trans hBound⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndFiniteCoverGivesItsActualScalarJetGraphEstimate

