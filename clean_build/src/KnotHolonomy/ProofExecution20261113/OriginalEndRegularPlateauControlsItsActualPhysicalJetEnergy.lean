import KnotHolonomy.ProofExecution20261113.OriginalEndConeHasItsActualFiniteRegularAndAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalEndPlateauSetsHaveTheirActualGraphCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalEndScalarCutoffHasItsActualSpatialGraphRows
import KnotHolonomy.ProofExecution20261113.OriginalEndRegularNormalizedChartsControlTheirActualPhysicalJets

/-! The original regular-domain plateau estimate in the actual patched cone measure. -/

noncomputable section

open Set Filter Function Topology Manifold Matrix Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators Matrix ENNReal InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalEndRegularPlateauControlsItsActualPhysicalJetEnergy

open CovariantSobolev
open OriginalEndConeHasItsActualFiniteRegularAndAxisCover (RegularChartData regularDomain)
open OriginalEndPlateauSetsHaveTheirActualGraphCutoffs
  (the_same_original_regular_plateau_has_its_actual_graph_cutoff)
open OriginalEndScalarCutoffHasItsActualSpatialGraphRows
  (the_same_original_end_scalar_cutoff_has_its_actual_spatial_graph_rows)
open OriginalEndRegularNormalizedChartsControlTheirActualPhysicalJets
  (the_same_original_end_regular_normalized_charts_control_their_actual_physical_jets)
open private toLp_sq_norm_integral from
  KnotHolonomy.ProofExecution20261113.OriginalEndFlatScalarCurlDivControlsItsActualFirstJet

/-- A fixed regular plateau in the same normalized chart controls the physical first-jet energy. -/
def ExpectedWholeB2388 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let J := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let W := WithLp 2 (E × ℝ)
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let Form := (p : P) → TangentSpace (𝓡 3) p →L[ℝ] ℝ
    let tensor := fun (a : Form) (p : P) => ContinuousMultilinearMap.ofSubsingleton ℝ
      (TangentSpace (𝓡 3) p) ℝ (0 : Fin 1) (a p)
    let readZero := fun (a : Form) (p : P) => (WithLp.toLp 2 (fun i => a p (e p i)) : E)
    let readJet := fun (a : Form) (p : P) => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
      jetAt ℝ g D (tensor a) 1 p ![e p ij.1, e p ij.2]) : J)
    let rows := fun j : J => (WithLp.toLp 2
      ((WithLp.toLp 2 (![j (1,2) - j (2,1), j (2,0) - j (0,2), j (0,1) - j (1,0)] :
        Fin 3 → ℝ) : E), -(∑ i : Fin 3, j (i,i))) : W)
    let readGraph := fun (a : Form) (p : P) => rows (readJet a p)
    ∀ (q : P) (F : RegularChartData K n hn q),
      let U₀ := regularDomain q F.L (F.r / 2)
      let U := regularDomain q F.L F.r
      IsOpen U₀ → IsCompact (closure U₀) → closure U₀ ⊆ U →
      ∃ Cstar : ℝ, 0 < Cstar ∧
        ∀ a : Form, SmoothTensor ℝ (tensor a) →
          MemLp (readZero a) 2 μ → MemLp (readJet a) 2 μ →
          MemLp (readGraph a) 2 μ ∧
          Real.sqrt (∫ p in U₀, ‖readJet a p‖ ^ 2 ∂μ) ≤ Cstar *
            (Real.sqrt (∫ p, ‖readGraph a p‖ ^ 2 ∂μ) +
              Real.sqrt (∫ p, ‖readZero a p‖ ^ 2 ∂μ))

private theorem norm_toLp_of_measure_le {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] {μ ν : Measure X} {f : X → Y} (hμν : μ ≤ ν)
    (hf : MemLp f 2 ν) (hf' : MemLp f 2 μ) :
    ‖hf'.toLp f‖ ≤ ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hμν)

private theorem pullback_l2_by_bounded_density {P E V : Type*} [MeasurableSpace P]
    [MeasurableSpace E] [NormedAddCommGroup V]
    (μ : Measure P) (ν : Measure E) (U : Set P) (B : Set E)
    (coord : P → E) (hCoord : AEMeasurable coord (μ.restrict U))
    (ρ : E → ℝ) (M : ℝ) (hM : 0 < M) (hB : MeasurableSet B)
    (hDensity : ∀ w ∈ B, ρ w ≤ M)
    (hMap : Measure.map coord (μ.restrict U) =
      (ν.restrict B).withDensity (fun w => ENNReal.ofReal (ρ w)))
    (f : E → V) (hf : MemLp f 2 ν) :
    ∃ hPull : MemLp (f ∘ coord) 2 (μ.restrict U),
      ‖hPull.toLp (f ∘ coord)‖ ≤ Real.sqrt M * ‖hf.toLp f‖ := by
  let νmap := Measure.map coord (μ.restrict U)
  let bound := ENNReal.ofReal M
  have hCapWithin : νmap ≤ bound • ν.restrict B := by
    dsimp only [νmap]
    rw [hMap, ← withDensity_const]
    exact withDensity_mono ((ae_restrict_mem hB).mono fun w hw => ENNReal.ofReal_le_ofReal (hDensity w hw))
  have hCap : νmap ≤ bound • ν := by
    refine hCapWithin.trans (Measure.le_iff'.mpr ?_)
    intro s
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (Measure.le_iff'.mp (Measure.restrict_le_self : ν.restrict B ≤ ν) s) (show 0 ≤ bound from zero_le)
  have hLarge : MemLp f 2 (bound • ν) := hf.smul_measure ENNReal.ofReal_ne_top
  have hMapLp : MemLp f 2 νmap := hLarge.mono_measure hCap
  have hPull := hMapLp.comp_of_map hCoord
  refine ⟨hPull, ?_⟩
  calc
    ‖hPull.toLp (f ∘ coord)‖ = ‖hMapLp.toLp f‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_map_measure hMapLp.aestronglyMeasurable hCoord]
    _ ≤ ‖hLarge.toLp f‖ := norm_toLp_of_measure_le hCap hLarge hMapLp
    _ = Real.sqrt M * ‖hf.toLp f‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp,
        eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hM),
        smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal hM.le, Real.sqrt_eq_rpow]
      norm_num

private theorem norm_toLp_le_sum {X F G H : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedAddCommGroup H]
    {f : X → F} {g : X → G} {h : X → H} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hPointwise : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * (‖g x‖ + ‖h x‖)) :
    ‖hf.toLp f‖ ≤ C * (‖hg.toLp g‖ + ‖hh.toLp h‖) := by
  let G' := fun x => ‖g x‖
  let H' := fun x => ‖h x‖
  have hG : MemLp G' 2 μ := hg.norm
  have hH : MemLp H' 2 μ := hh.norm
  have hSum : MemLp (G' + H') 2 μ := hG.add hH
  have hBound : ‖hf.toLp f‖ ≤ C * ‖hSum.toLp (G' + H')‖ := by
    have hE : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖(G' + H') x‖ := hPointwise.mono (fun x hx => by
      simpa only [Pi.add_apply, G', H', Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg (norm_nonneg (g x)) (norm_nonneg (h x)))] using hx)
    rw [Lp.norm_toLp, Lp.norm_toLp, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSum.eLpNorm_ne_top)
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf.aestronglyMeasurable hE 2)
  have hGNorm : ‖hG.toLp G'‖ = ‖hg.toLp g‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm g hg.aestronglyMeasurable]
  have hHNorm : ‖hH.toLp H'‖ = ‖hh.toLp h‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm h hh.aestronglyMeasurable]
  apply hBound.trans
  apply mul_le_mul_of_nonneg_left _ hC
  rw [MemLp.toLp_add hG hH, ← hGNorm, ← hHNorm]
  exact norm_add_le _ _

private theorem sqrt_integral_sq_eq_toLp {X V : Type*}
    [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure X} {f : X → V} (hf : MemLp f 2 μ) :
    Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖hf.toLp f‖ := by
  rw [← toLp_sq_norm_integral hf, Real.sqrt_sq (norm_nonneg _)]

/-- The actual regular plateau estimate on the original smooth scalar one-form. -/
theorem the_same_original_end_regular_plateau_controls_its_actual_physical_jet_energy :
    ExpectedWholeB2388 := by
  classical
  intro K n hnpos hn P E J W μ g e D Form tensor readZero readJet rows readGraph
    q F U₀ U hU₀ hU₀compact hClosure
  let c := extChartAt (𝓡 3) q
  let coord : P → E := fun p => F.L.symm (c p - c q)
  let z : E → E := fun w => c q + F.L w
  let oldCoordinates := fun w => SourceCoordinateDensity.coordinates K 1 (c.symm (z w))
  let ρ := fun w => |(fderiv ℝ oldCoordinates w).toLinearMap.det| *
    SourceCoordinateDensity.density K (n : ℝ) 1 (oldCoordinates w)
  have hSmall : U₀ ⊆ U := subset_closure.trans hClosure
  obtain ⟨_, _, hM, hChartC, _, hDensity, hMap, hLocal⟩ := F.estimate
  have hCut := the_same_original_regular_plateau_has_its_actual_graph_cutoff K n hn q F.L F.r
  have hU : MeasurableSet U := hCut.2.1
  obtain ⟨χ, dMax, hχ, hχSupport, _, hSupportU, hZero, hOne, _, _, _, _, hdMax, hCutBounds⟩ :=
    hCut.2.2 U₀ hU₀compact hClosure
  obtain ⟨B, hB, hInverse⟩ :=
    the_same_original_end_regular_normalized_charts_control_their_actual_physical_jets K n hn q F
  let scale := Real.sqrt F.M * F.C
  let weight := 1 + 6 * dMax
  have hScale : 0 ≤ scale := mul_nonneg (Real.sqrt_nonneg _) hChartC.le
  have hWeight : 1 ≤ weight := by dsimp only [weight]; linarith
  let Cstar := B * (scale * weight + 1)
  have hCstar : 0 < Cstar := mul_pos hB (by
    have : 0 ≤ scale * weight := mul_nonneg hScale (zero_le_one.trans hWeight)
    linarith)
  refine ⟨Cstar, hCstar, ?_⟩
  intro a ha haZero haJet
  let b : Form := fun p => χ p • a p
  obtain ⟨hb, _, hJetRow, _, _, _, hGraphBound⟩ :=
    the_same_original_end_scalar_cutoff_has_its_actual_spatial_graph_rows K n hnpos hn a χ ha hχ
  obtain ⟨hbZero, _, haGraph, hbGraph, hReadZeroBound, _, hReadGraphBound⟩ :=
    hGraphBound 1 dMax zero_le_one hdMax (fun p => (hCutBounds p).1)
      (fun p => (hCutBounds p).2) haZero haJet
  have hbSupport : ∃ S : Set P, IsCompact S ∧ S ⊆ U ∧ ∀ p ∉ S, b p = 0 := by
    refine ⟨tsupport χ, hχSupport, hSupportU, ?_⟩
    intro p hp
    dsimp only [b]
    rw [hZero p hp, zero_smul]
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let coef (i : Fin 3) (w : E) :=
    if w ∈ Metric.ball (0 : E) F.r then
      b (c.symm (z w)) (mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm (z w) (F.L (basis i)))
    else 0
  let flat (w : E) : J := WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
    fderiv ℝ (coef ij.2) w (basis ij.1))
  obtain ⟨_, hFlat, hbZero', hbGraph', hFlatBound⟩ := hLocal b hb hbSupport
  have hFlatMem : MemLp flat 2 (volume : Measure E) := hFlat
  have hFlatNorm : ‖hFlatMem.toLp flat‖ ≤ F.C *
      (‖hbGraph.toLp (readGraph b)‖ + ‖hbZero.toLp (readZero b)‖) := hFlatBound
  have hPoint (p : P) (hp : p ∈ U) : ‖readJet b p‖ ≤ B *
      (‖flat (coord p)‖ + ‖readZero b p‖) := (hInverse b hb).2 p hp
  have hEqOn (p : P) (hp : p ∈ U₀) : readJet b p = readJet a p := by
    have hGerm : χ =ᶠ[𝓝 p] (fun _ : P => (1 : ℝ)) := by
      filter_upwards [hU₀.mem_nhds hp] with p' hp'
      exact hOne p' hp'
    have hDeriv : mfderiv (𝓡 3) 𝓘(ℝ,ℝ) χ p = 0 := by
      rw [hGerm.mfderiv_eq, mfderiv_const]
      ext v
      simp
    apply WithLp.ofLp_injective 2
    funext ij
    change readJet b p ij = readJet a p ij
    rw [hJetRow, hOne p hp, hDeriv]
    simp only [one_mul, _root_.zero_apply, map_zero, zero_mul, add_zero]
    rfl
  have hCoord : ContinuousOn coord c.source :=
    F.L.symm.continuous.comp_continuousOn ((continuousOn_extChartAt q).sub continuousOn_const)
  have hCoordAE : AEMeasurable coord (μ.restrict U) :=
    (hCoord.mono inter_subset_left).aemeasurable hU
  have hρ (w : E) (hw : w ∈ Metric.ball 0 F.r) : ρ w ≤ F.M :=
    (hDensity w (Metric.ball_subset_closedBall hw)).2.2
  obtain ⟨hPull, hPullNorm⟩ := pullback_l2_by_bounded_density μ (volume : Measure E)
    U (Metric.ball 0 F.r) coord hCoordAE ρ F.M hM Metric.isOpen_ball.measurableSet hρ hMap flat hFlatMem
  have hRestrict : μ.restrict U₀ ≤ μ.restrict U := μ.restrict_mono_set hSmall
  have hPull₀ := hPull.mono_measure hRestrict
  have hbZero₀ := hbZero.restrict U₀
  have haJet₀ := haJet.restrict U₀
  have hPull₀Norm := norm_toLp_of_measure_le hRestrict hPull hPull₀
  have hbZero₀Norm := norm_toLp_of_measure_le Measure.restrict_le_self hbZero hbZero₀
  have hAE : ∀ᵐ p ∂(μ.restrict U₀), ‖readJet a p‖ ≤ B *
      (‖(flat ∘ coord) p‖ + ‖readZero b p‖) := by
    filter_upwards [ae_restrict_mem hU₀.measurableSet] with p hp
    rw [← hEqOn p hp]
    exact hPoint p (hSmall hp)
  have hLocalNorm := norm_toLp_le_sum haJet₀ hPull₀ hbZero₀ hB.le hAE
  have hZeroNorm : ‖hbZero.toLp (readZero b)‖ ≤ ‖haZero.toLp (readZero a)‖ := by
    simpa only [one_mul] using hReadZeroBound
  have hGraphNorm : ‖hbGraph.toLp (readGraph b)‖ ≤
      ‖haGraph.toLp (readGraph a)‖ + 6 * dMax * ‖haZero.toLp (readZero a)‖ := by
    simpa only [one_mul] using hReadGraphBound
  let graphNorm := ‖haGraph.toLp (readGraph a)‖
  let zeroNorm := ‖haZero.toLp (readZero a)‖
  have hGraphPlus : ‖hbGraph.toLp (readGraph b)‖ + ‖hbZero.toLp (readZero b)‖ ≤
      weight * (graphNorm + zeroNorm) := by
    have hGraphMul : graphNorm ≤ weight * graphNorm :=
      le_mul_of_one_le_left (norm_nonneg _) hWeight
    calc
      _ ≤ (graphNorm + 6 * dMax * zeroNorm) + zeroNorm := add_le_add hGraphNorm hZeroNorm
      _ = graphNorm + weight * zeroNorm := by dsimp only [weight]; ring
      _ ≤ weight * graphNorm + weight * zeroNorm := add_le_add hGraphMul le_rfl
      _ = _ := (mul_add _ _ _).symm
  have hRescale : ‖hPull₀.toLp (flat ∘ coord)‖ ≤ scale * (weight * (graphNorm + zeroNorm)) := by
    calc
      _ ≤ Real.sqrt F.M * ‖hFlatMem.toLp flat‖ := hPull₀Norm.trans hPullNorm
      _ ≤ Real.sqrt F.M * (F.C * (‖hbGraph.toLp (readGraph b)‖ + ‖hbZero.toLp (readZero b)‖)) :=
        mul_le_mul_of_nonneg_left hFlatNorm (Real.sqrt_nonneg _)
      _ = scale * (‖hbGraph.toLp (readGraph b)‖ + ‖hbZero.toLp (readZero b)‖) := by
        dsimp only [scale]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hGraphPlus hScale
  refine ⟨haGraph, ?_⟩
  rw [sqrt_integral_sq_eq_toLp haJet₀, sqrt_integral_sq_eq_toLp haGraph,
    sqrt_integral_sq_eq_toLp haZero]
  change ‖haJet₀.toLp (readJet a)‖ ≤ Cstar * (graphNorm + zeroNorm)
  calc
    _ ≤ B * (‖hPull₀.toLp (flat ∘ coord)‖ + ‖hbZero₀.toLp (readZero b)‖) := hLocalNorm
    _ ≤ B * (scale * (weight * (graphNorm + zeroNorm)) + (graphNorm + zeroNorm)) := by
      have hZero : ‖hbZero₀.toLp (readZero b)‖ ≤ graphNorm + zeroNorm :=
        (hbZero₀Norm.trans hZeroNorm).trans (le_add_of_nonneg_left (norm_nonneg _))
      exact mul_le_mul_of_nonneg_left (add_le_add hRescale hZero) hB.le
    _ = _ := by dsimp only [Cstar]; ring

end KnotHolonomy.ProofExecution20261113.OriginalEndRegularPlateauControlsItsActualPhysicalJetEnergy
