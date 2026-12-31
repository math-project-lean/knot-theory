import KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualLinearCore
import KnotHolonomy.ProofExecution20261113.OriginalEndConeHasItsActualFiniteRegularAndAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalEndFiniteCoverGivesItsActualScalarJetGraphEstimate
import KnotHolonomy.ProofExecution20261113.OriginalEndRegularPlateauHasItsActualCompactValueCoordinates
import KnotHolonomy.ProofExecution20261113.CompactlySupportedSpatialCoefficientsHaveTheirActualRellichSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalEndAxisPlateauHasItsActualCompactValueCoordinates

noncomputable section

open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators Matrix InnerProductSpace Classical
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasItsActualCompactValueProjection

set_option linter.unusedVariables false in
def ExpectedWholeB2399 : Prop :=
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
    let graph := fun a : Core => (WithLp.toLp 2
      (a.property.2.2.1.toLp (readZero a.val), a.property.2.2.2.toLp (readJet a.val)) :
        WithLp 2 (H × H₁))
    let X := (Submodule.span ℝ (range graph)).topologicalClosure
    IsCompactOperator (fun (x : X) => (WithLp.ofLp x.val).1)


open OriginalEndConeHasItsActualFiniteRegularAndAxisCover
open KnotHolonomy.Dots.Development.ReferenceConnection
open private finite_cover_integral_bound from
  KnotHolonomy.ProofExecution20261113.OriginalEndFiniteCoverGivesItsActualScalarJetGraphEstimate
open private pullback_l2_by_bounded_density norm_toLp_of_measure_le from
  KnotHolonomy.ProofExecution20261113.OriginalEndRegularPlateauControlsItsActualPhysicalJetEnergy
open private toLp_sq_norm_integral from
  KnotHolonomy.ProofExecution20261113.OriginalEndFlatScalarCurlDivControlsItsActualFirstJet

private abbrev Spatial := EuclideanSpace ℝ (Fin 3)
private abbrev SpatialJet := EuclideanSpace ℝ (Fin 3 × Fin 3)
private abbrev SpatialLp := Lp ℝ 2 (volume : Measure Spatial)
private abbrev axisBasis := EuclideanSpace.basisFun (Fin 3) ℝ

private def flatJet (v : Spatial → Spatial) (x : Spatial) : SpatialJet :=
  WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => fderiv ℝ v x (axisBasis ij.1) ij.2)

private theorem lp_norm_le_mul {X Y Z : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] [NormedAddCommGroup Z] {μ : Measure X}
    {f : X → Y} {g : X → Z} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖g x‖) :
    ‖hf.toLp f‖ ≤ C * ‖hg.toLp g‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf.aestronglyMeasurable h 2)

private theorem coord_memLp {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure X} {v : X → EuclideanSpace ℝ ι} (hv : MemLp v 2 μ) (i : ι) :
    MemLp (fun x => v x i) 2 μ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i).comp_memLp' hv

private theorem coord_lp_norm_le {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure X} {v : X → EuclideanSpace ℝ ι} (hv : MemLp v 2 μ) (i : ι) :
    ‖(coord_memLp hv i).toLp (fun x => v x i)‖ ≤ ‖hv.toLp v‖ := by
  simpa only [one_mul] using lp_norm_le_mul (coord_memLp hv i) hv zero_le_one
    (Filter.Eventually.of_forall (fun x => by simpa only [one_mul] using PiLp.norm_apply_le (v x) i))

private theorem scalar_derivative_eq_flat (v : Spatial → Spatial) (hv : ContDiff ℝ ∞ v)
    (x : Spatial) (i j : Fin 3) :
    fderiv ℝ (fun y => v y i) x (axisBasis j) = flatJet v x (j,i) := by
  let e : Spatial →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i
  have hd := (hv.differentiable (by simp) x).hasFDerivAt
  have h := (e.hasFDerivAt.comp x hd).fderiv
  exact congrArg (fun l : Spatial →L[ℝ] ℝ => l (axisBasis j)) h

/-- All entries in a chart share its actual fixed compact support and the
uniform bound on its actual value and derivative rows. -/
private structure SpatialSequence where
  support : Set Spatial
  isCompact : IsCompact support
  value : ℕ → Spatial → Spatial
  smooth : ∀ j, ContDiff ℝ ∞ (value j)
  supported : ∀ j, Function.support (value j) ⊆ support
  memValue : ∀ j, MemLp (value j) 2 (volume : Measure Spatial)
  memJet : ∀ j, MemLp (flatJet (value j)) 2 (volume : Measure Spatial)
  bounded : ∃ C : ℝ, ∀ j,
    ‖(memValue j).toLp (value j)‖ + ‖(memJet j).toLp (flatJet (value j))‖ ≤ C

private def SpatialSequence.scalar (d : SpatialSequence) (i : Fin 3) (j : ℕ) : SpatialLp :=
  (coord_memLp (d.memValue j) i).toLp (fun x => d.value j x i)

private theorem SpatialSequence.scalar_bound (d : SpatialSequence) (i : Fin 3) (j : ℕ) :
    let f := fun x => d.value j x i
    ∃ hd : ∀ k : Fin 3, MemLp (fun x => fderiv ℝ f x (axisBasis k)) 2 (volume : Measure Spatial),
      ‖d.scalar i j‖ + (∑ k : Fin 3, ‖(hd k).toLp (fun x => fderiv ℝ f x (axisBasis k))‖) ≤
        3 * (‖(d.memValue j).toLp (d.value j)‖ +
          ‖(d.memJet j).toLp (flatJet (d.value j))‖) := by
  intro f
  have hEq (k : Fin 3) : (fun x => fderiv ℝ f x (axisBasis k)) =
      fun x => flatJet (d.value j) x (k,i) :=
    funext fun x => scalar_derivative_eq_flat (d.value j) (d.smooth j) x i k
  have hd (k : Fin 3) : MemLp (fun x => fderiv ℝ f x (axisBasis k)) 2 (volume : Measure Spatial) := by
    rw [hEq k]
    exact coord_memLp (d.memJet j) (k,i)
  have hDeriv (k : Fin 3) :
      ‖(hd k).toLp (fun x => fderiv ℝ f x (axisBasis k))‖ ≤
        ‖(d.memJet j).toLp (flatJet (d.value j))‖ := by
    simpa only [hEq k] using coord_lp_norm_le (d.memJet j) (k,i)
  have hSum : (∑ k : Fin 3, ‖(hd k).toLp (fun x => fderiv ℝ f x (axisBasis k))‖) ≤
      3 * ‖(d.memJet j).toLp (flatJet (d.value j))‖ := by
    calc
      _ ≤ ∑ _ : Fin 3, ‖(d.memJet j).toLp (flatJet (d.value j))‖ :=
        Finset.sum_le_sum fun k _ => hDeriv k
      _ = _ := by simp
  refine ⟨hd, ?_⟩
  have hVal := coord_lp_norm_le (d.memValue j) i
  change ‖d.scalar i j‖ ≤ ‖(d.memValue j).toLp (d.value j)‖ at hVal
  linarith only [add_le_add hVal hSum, norm_nonneg ((d.memValue j).toLp (d.value j))]

private theorem SpatialSequence.energy_eq (d : SpatialSequence) (j k : ℕ) :
    (∫ x, ‖d.value j x - d.value k x‖ ^ 2 ∂(volume : Measure Spatial)) =
      ∑ i : Fin 3, ‖d.scalar i j - d.scalar i k‖ ^ 2 := by
  let f (i : Fin 3) (x : Spatial) := ‖d.value j x i - d.value k x i‖ ^ 2
  have hInt (i : Fin 3) : Integrable (f i) (volume : Measure Spatial) :=
    ((coord_memLp (d.memValue j) i).sub (coord_memLp (d.memValue k) i)).integrable_norm_pow
      (p := 2) (by decide)
  calc
    _ = ∫ x, ∑ i : Fin 3, f i x ∂(volume : Measure Spatial) := by
      apply integral_congr_ae (Filter.Eventually.of_forall ?_)
      intro x
      simp only [EuclideanSpace.real_norm_sq_eq, f, Real.norm_eq_abs, sq_abs]
      rfl
    _ = ∑ i : Fin 3, ∫ x, f i x ∂(volume : Measure Spatial) :=
      integral_finsetSum _ (fun i _ => hInt i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have hh := toLp_sq_norm_integral ((coord_memLp (d.memValue j) i).sub
        (coord_memLp (d.memValue k) i))
      rw [MemLp.toLp_sub] at hh
      exact hh.symm

private theorem finite_simultaneous_subsequence {I H : Type*} [Fintype I] [UniformSpace H]
    (u : I → ℕ → H)
    (step : ∀ i (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ CauchySeq (fun j => u i (φ (ψ j)))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, CauchySeq (fun j => u i (φ j)) := by
  classical
  have main (s : Finset I) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i ∈ s, CauchySeq (fun j => u i (φ j)) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨id, strictMono_id, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨φ, hφ, hs⟩ := ih
      obtain ⟨ψ, hψ, hNew⟩ := step i φ hφ
      refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact hNew
      · exact (hs k hks).comp_tendsto hψ.tendsto_atTop
  obtain ⟨φ, hφ, h⟩ := main Finset.univ
  exact ⟨φ, hφ, fun i => h i (Finset.mem_univ i)⟩

private theorem cauchy_of_squared_distance {H : Type*} [NormedAddCommGroup H] (u : ℕ → H)
    (hSq : Tendsto (fun m : ℕ × ℕ => ‖u m.1 - u m.2‖^2) atTop (𝓝 0)) :
    CauchySeq u := by
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  have hS := (Real.continuous_sqrt.tendsto 0).comp hSq
  change Tendsto (fun m : ℕ × ℕ => Real.sqrt (‖u m.1 - u m.2‖^2)) atTop
    (𝓝 (Real.sqrt 0)) at hS
  simpa only [Real.sqrt_zero, Real.sqrt_sq_eq_abs, abs_norm, dist_eq_norm] using hS

private theorem compact_of_bounded_dense_sequence {X H C : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (value : X →L[ℝ] H) (inGraph : C → X) (hDense : DenseRange inGraph)
    (hValueDist : ∀ x y, dist (value x) (value y) ≤ dist x y)
    (hCoreSequence : ∀ a : ℕ → C, (∀ j, ‖inGraph (a j)‖ ≤ 2) →
      ∃ (φ : ℕ → ℕ) (v : H), StrictMono φ ∧
        Tendsto (fun j => value (inGraph (a (φ j)))) atTop (𝓝 v)) :
    IsCompactOperator (value : X → H) := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (value : X →ₗ[ℝ] H) zero_lt_one).mpr
  apply IsSeqCompact.isCompact
  intro y hy
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp only [ε]; positivity
  have hεLe (j : ℕ) : ε j ≤ 1 := by
    dsimp only [ε]
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have hNear (j : ℕ) : ∃ x : X, x ∈ Metric.closedBall (0 : X) 1 ∧
      dist (y j) (value x) < ε j := by
    obtain ⟨z, ⟨x, hx, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp (hy j) (ε j) (hε j)
    exact ⟨x, hx, hd⟩
  choose x hx hNear using hNear
  have hApp (j : ℕ) : ∃ a : C, dist (x j) (inGraph a) < ε j := by
    obtain ⟨z, ⟨a, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp (hDense (x j)) (ε j) (hε j)
    exact ⟨a, hd⟩
  choose a ha using hApp
  have hBound (j : ℕ) : ‖inGraph (a j)‖ ≤ 2 := by
    have hXDist : dist (x j) 0 ≤ 1 := hx j
    rw [dist_zero_right] at hXDist
    have hd : ‖inGraph (a j) - x j‖ < ε j := by
      rw [← dist_eq_norm, dist_comm (inGraph (a j)) (x j)]
      exact ha j
    calc
      _ = ‖inGraph (a j) - x j + x j‖ := by rw [sub_add_cancel]
      _ ≤ ‖inGraph (a j) - x j‖ + ‖x j‖ := norm_add_le _ _
      _ ≤ 2 := (add_le_add (hd.le.trans (hεLe j)) hXDist).trans_eq (by norm_num)
  obtain ⟨φ, v, hφ, hConv⟩ := hCoreSequence a hBound
  have hDist (j : ℕ) : dist (value (inGraph (a j))) (y j) ≤ 2 * ε j := by
    have h₀ : dist (value (inGraph (a j))) (value (x j)) ≤ ε j := by
      calc
        _ ≤ dist (inGraph (a j)) (x j) := hValueDist _ _
        _ = dist (x j) (inGraph (a j)) := dist_comm _ _
        _ ≤ ε j := (ha j).le
    have h₁ : dist (value (x j)) (y j) ≤ ε j :=
      (dist_comm _ _).le.trans (hNear j).le
    exact (dist_triangle _ (value (x j)) _).trans ((add_le_add h₀ h₁).trans_eq (two_mul _).symm)
  have hεLim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hεSub := hεLim.comp hφ.tendsto_atTop
  change Tendsto (fun j => ε (φ j)) atTop (𝓝 0) at hεSub
  have hTwo := hεSub.const_mul (2 : ℝ)
  rw [mul_zero] at hTwo
  have hDistLim : Tendsto (fun j => dist (value (inGraph (a (φ j)))) (y (φ j))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun j => hDist (φ j)) hTwo
  have hLim : Tendsto (y ∘ φ) atTop (𝓝 v) := hConv.congr_dist hDistLim
  exact ⟨v, isClosed_closure.mem_of_tendsto hLim (Filter.Eventually.of_forall fun j => hy (φ j)),
    φ, hφ, hLim⟩

private theorem regular_energy_from_actual_pullback {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (U₀ U : Set P) (B : Set Spatial)
    (hU₀ : MeasurableSet U₀) (hSmall : U₀ ⊆ U) (hB : MeasurableSet B)
    (coord : P → Spatial) (hCoord : AEMeasurable coord (μ.restrict U))
    (ρ : Spatial → ℝ) (M C : ℝ) (hM : 0 < M) (hC : 0 ≤ C)
    (hρ : ∀ w ∈ B, ρ w ≤ M)
    (hMap : Measure.map coord (μ.restrict U) =
      ((volume : Measure Spatial).restrict B).withDensity (fun w => ENNReal.ofReal (ρ w)))
    (v : P → Spatial) (w : Spatial → Spatial) (hv : MemLp v 2 μ)
    (hw : MemLp w 2 (volume : Measure Spatial))
    (hPoint : ∀ p ∈ U₀, ‖v p‖ ≤ C * ‖w (coord p)‖) :
    (∫ p in U₀, ‖v p‖ ^ 2 ∂μ) ≤ (C * Real.sqrt M)^2 *
      (∫ x, ‖w x‖ ^ 2 ∂(volume : Measure Spatial)) := by
  obtain ⟨hPull, hNorm⟩ := pullback_l2_by_bounded_density μ volume U B
    coord hCoord ρ M hM hB hρ hMap w hw
  have hLe : μ.restrict U₀ ≤ μ.restrict U := μ.restrict_mono_set hSmall
  let hw₀ := hPull.mono_measure hLe
  let hv₀ := hv.restrict U₀
  have hPointAE : ∀ᵐ p ∂(μ.restrict U₀), ‖v p‖ ≤ C * ‖(w ∘ coord) p‖ :=
    (ae_restrict_mem hU₀).mono hPoint
  have hBound : ‖hv₀.toLp v‖ ≤ (C * Real.sqrt M) * ‖hw.toLp w‖ := by
    calc
      _ ≤ C * ‖hw₀.toLp (w ∘ coord)‖ := lp_norm_le_mul hv₀ hw₀ hC hPointAE
      _ ≤ C * (Real.sqrt M * ‖hw.toLp w‖) :=
        mul_le_mul_of_nonneg_left ((norm_toLp_of_measure_le hLe hPull hw₀).trans hNorm) hC
      _ = _ := (mul_assoc _ _ _).symm
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hBound 2
  rwa [toLp_sq_norm_integral hv₀, mul_pow, toLp_sq_norm_integral hw] at hSq

set_option maxHeartbeats 9000000 in
set_option linter.style.haveILetI false in
/-- Compactness of the literal physical value projection of the original
three-dimensional closed scalar one-form graph. -/
theorem the_same_original_end_closed_scalar_graph_has_its_actual_compact_value_projection :
    ExpectedWholeB2399 := by
  classical
  intro K n hnpos hn P μ g e Dref L V H H₁ W E F T Φ R liftOnAxis readZero readJet Core graph X
  let value : X →L[ℝ] H := (ContinuousLinearMap.fst ℝ H H₁).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ H H₁).toContinuousLinearMap.comp X.subtypeL)
  change IsCompactOperator (value : X → H)
  let inGraph (a : Core) : X := ⟨graph a,
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a,rfl⟩)⟩
  obtain ⟨_, hAdd, hSmul, _, hDense, _, _⟩ :=
    OriginalEndScalarOneFormGraphHasItsActualLinearCore.the_original_end_scalar_one_form_graph_has_its_actual_linear_core
      K n hnpos hn
  have hCoreSub (a b : Core) : ∃ d : Core, d.val = a.val - b.val := by
    obtain ⟨nb, hnb, _⟩ := hSmul (-1) b
    obtain ⟨d, hd, _⟩ := hAdd a nb
    refine ⟨d, ?_⟩
    rw [hd, hnb]
    funext q
    change a.val q + (-1 : ℝ) • b.val q = a.val q - b.val q
    exact (congrArg (a.val q + ·) (neg_one_smul ℝ (b.val q))).trans (sub_eq_add_neg _ _).symm
  have hValueBound (x : X) : ‖value x‖ ≤ ‖x‖ := WithLp.norm_fst_le H x.val
  have hValueDist (x y : X) : dist (value x) (value y) ≤ dist x y := by
    simpa only [dist_eq_norm, value.map_sub] using hValueBound (x-y)
  have hGraphBound (a : Core) :
      ‖a.property.2.2.1.toLp (readZero a.val)‖ + ‖a.property.2.2.2.toLp (readJet a.val)‖ ≤
        2 * ‖graph a‖ := by
    rw [two_mul]
    exact add_le_add (WithLp.norm_fst_le H (graph a)) (WithLp.norm_snd_le H (graph a))
  let radius := innerRadius K
  have hRadius : 0 < radius := innerRadius_pos K
  obtain ⟨A, Q, chart, _, hAxis, _, _, hRegular, hCover⟩ :=
    OriginalEndConeHasItsActualFiniteRegularAndAxisCover.the_same_original_end_cone_has_its_actual_finite_regular_and_axis_cover
      K n hnpos hn radius hRadius le_rfl
  let U (c : A) : Set P := axisRegion K (radius / 2) c.val
  let U₀ (q : Q) : Set P := regularDomain q.val (chart q.val).L ((chart q.val).r / 2)
  have hUMeas (c : A) : MeasurableSet (U c) := (hAxis c.val c.property).2.2.1
  have hVMeas (q : Q) : MeasurableSet (U₀ q) := (hRegular q.val q.property).2.2.1
  have hCoverActual (p : P) : (∃ c : A, p ∈ U c) ∨ (∃ q : Q, p ∈ U₀ q) := by
    have hp : p ∈ (Set.univ : Set P) := mem_univ p
    rw [← hCover] at hp
    rcases hp with hp | hp
    · obtain ⟨c, hc, hp⟩ := mem_iUnion₂.mp hp
      exact Or.inl ⟨⟨c,hc⟩,hp⟩
    · obtain ⟨q, hq, hp⟩ := mem_iUnion₂.mp hp
      exact Or.inr ⟨⟨q,hq⟩,hp⟩
  have hCoreSequence (a : ℕ → Core) (hBound : ∀ j, ‖inGraph (a j)‖ ≤ 2) :
      ∃ (φ : ℕ → ℕ) (v : H), StrictMono φ ∧
        Tendsto (fun j => value (inGraph (a (φ j)))) atTop (𝓝 v) := by
    let physical (j k : ℕ) (p : P) : Spatial := readZero (a j).val p - readZero (a k).val p
    have hPhysical (j k : ℕ) : MemLp (physical j k) 2 μ :=
      (a j).property.2.2.1.sub (a k).property.2.2.1
    have hInputBound (j : ℕ) :
        ‖(a j).property.2.2.1.toLp (readZero (a j).val)‖ +
          ‖(a j).property.2.2.2.toLp (readJet (a j).val)‖ ≤ 4 :=
      (hGraphBound (a j)).trans (by
        have hj : ‖graph (a j)‖ ≤ 2 := hBound j
        linarith only [hj])
    have hAxisFamily (c : A) : ∃ d : SpatialSequence,
        ∀ j k, (∫ p in U c, ‖physical j k p‖^2 ∂μ) ≤
          ∫ w, ‖d.value j w - d.value k w‖^2 ∂(volume : Measure Spatial) := by
      obtain ⟨_, _, _, _, _, hOpen, hCompact, hWithin, _⟩ := hAxis c.val c.property
      obtain ⟨S, C, lift, hS, _, hC, hRows, hExact⟩ :=
        OriginalEndAxisPlateauHasItsActualCompactValueCoordinates.the_same_original_end_axis_plateau_has_its_actual_compact_value_coordinates
          K n hnpos hn c.val radius hRadius le_rfl hOpen hCompact hWithin
      have hLp (j : ℕ) := (hRows (a j)).2.2.2
      choose hv hf hNorm using hLp
      let d : SpatialSequence :=
        { support := S
          isCompact := hS
          value := fun j => lift (a j)
          smooth := fun j => (hRows (a j)).1
          supported := fun j => (hRows (a j)).2.1
          memValue := hv
          memJet := hf
          bounded := ⟨C * 4, fun j => (hNorm j).trans
            (mul_le_mul_of_nonneg_left (hInputBound j) hC.le)⟩ }
      refine ⟨d, ?_⟩
      intro j k
      calc
        _ ≤ (n : ℝ) * (∫ p in U c, ‖physical j k p‖^2 ∂μ) :=
          le_mul_of_one_le_left (integral_nonneg fun p => sq_nonneg _) (by exact_mod_cast hnpos)
        _ = ∫ w in axisCoordinateRegion K (radius / 2) c.val,
              ‖d.value j w - d.value k w‖^2 ∂(volume : Measure Spatial) :=
          (hExact (a j) (a k)).symm
        _ ≤ _ := integral_mono_measure Measure.restrict_le_self
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (((hv j).sub (hv k)).integrable_norm_pow (p := 2) (by decide))
    have hRegFamily (q : Q) : ∃ (d : SpatialSequence) (C : ℝ), 0 ≤ C ∧
        ∀ j k, (∫ p in U₀ q, ‖physical j k p‖^2 ∂μ) ≤
          C * (∫ w, ‖d.value j w - d.value k w‖^2 ∂(volume : Measure Spatial)) := by
      let Fq := chart q.val
      let c := extChartAt (𝓡 3) q.val
      let coord : P → Spatial := fun p => Fq.L.symm (c p - c q.val)
      let z : Spatial → Spatial := fun w => c q.val + Fq.L w
      let old := fun w => SourceCoordinateDensity.coordinates K 1 (c.symm (z w))
      let ρ := fun w => |(fderiv ℝ old w).toLinearMap.det| *
        SourceCoordinateDensity.density K (n : ℝ) 1 (old w)
      let big := regularDomain q.val Fq.L Fq.r
      obtain ⟨_, hOpen, hMeas₀, hMeas, hCompact, hWithin⟩ := hRegular q.val q.property
      obtain ⟨χ, C, _, _, _, _, hC, hRows⟩ :=
        OriginalEndRegularPlateauHasItsActualCompactValueCoordinates.the_same_original_end_regular_plateau_has_its_actual_compact_value_coordinates
          K n hnpos hn q.val Fq hOpen hCompact hWithin
      obtain ⟨hr, _, hM, _, _, hDensity, hMap, _⟩ := Fq.estimate
      have hCoord : ContinuousOn coord c.source :=
        Fq.L.symm.continuous.comp_continuousOn ((continuousOn_extChartAt q.val).sub continuousOn_const)
      have hCoordAE : AEMeasurable coord (μ.restrict big) :=
        (hCoord.mono inter_subset_left).aemeasurable hMeas
      have hρ (x : Spatial) (hx : x ∈ Metric.ball (0 : Spatial) Fq.r) : ρ x ≤ Fq.M :=
        (hDensity x (Metric.ball_subset_closedBall hx)).2.2
      let coef (f : F) (i : Fin 3) (w : Spatial) : ℝ :=
        if w ∈ Metric.ball (0 : Spatial) Fq.r then
          (χ (c.symm (z w)) • f (c.symm (z w)))
            (mfderiv 𝓘(ℝ,Spatial) (𝓡 3) c.symm (z w) (Fq.L (axisBasis i)))
        else 0
      let v (a : Core) (w : Spatial) : Spatial := WithLp.toLp 2 (fun i => coef a.val i w)
      have hRowsAt (a : Core) := hRows a.val a.property.1 a.property.2.2.1 a.property.2.2.2
      have hAll (a : Core) :
          ∃ (hv : MemLp (v a) 2 (volume : Measure Spatial))
            (hf : MemLp (flatJet (v a)) 2 (volume : Measure Spatial)),
            ‖hv.toLp (v a)‖ + ‖hf.toLp (flatJet (v a))‖ ≤ C *
              (‖a.property.2.2.1.toLp (readZero a.val)‖ + ‖a.property.2.2.2.toLp (readJet a.val)‖) := by
        have hEq (w : Spatial) (ij : Fin 3 × Fin 3) :
            flatJet (v a) w ij = fderiv ℝ (coef a.val ij.2) w (axisBasis ij.1) :=
          (scalar_derivative_eq_flat (v a) ((contDiff_piLp 2).2 (fun i => ((hRowsAt a).1 i).1))
            w ij.2 ij.1).symm
        have hFlatEq : flatJet (v a) = fun w => (WithLp.toLp 2
            (fun ij : Fin 3 × Fin 3 => fderiv ℝ (coef a.val ij.2) w (axisBasis ij.1)) : SpatialJet) := by
          funext w
          apply PiLp.ext
          exact hEq w
        rw [hFlatEq]
        exact (hRowsAt a).2.2
      choose hv hf hNorm using fun j => hAll (a j)
      let d : SpatialSequence :=
        { support := Metric.closedBall 0 Fq.r
          isCompact := isCompact_closedBall _ _
          value := fun j => v (a j)
          smooth := fun j => (contDiff_piLp 2).2 (fun i => ((hRowsAt (a j)).1 i).1)
          supported := by
            intro j w hw
            by_contra hOut
            apply hw
            apply PiLp.ext
            intro i
            exact Function.notMem_support.mp (fun h => hOut (((hRowsAt (a j)).1 i).2 h))
          memValue := hv
          memJet := hf
          bounded := ⟨C * 4, fun j => (hNorm j).trans
            (mul_le_mul_of_nonneg_left (hInputBound j) hC.le)⟩ }
      refine ⟨d, (C * Real.sqrt Fq.M)^2, sq_nonneg _, ?_⟩
      intro j k
      obtain ⟨b, hb⟩ := hCoreSub (a j) (a k)
      have hRead (p : P) : readZero b.val p = physical j k p := by
        apply PiLp.ext
        intro i
        change b.val p (e p i) = (a j).val p (e p i) - (a k).val p (e p i)
        exact congrArg (fun d : TangentSpace (𝓡 3) p →L[ℝ] ℝ => d (e p i)) (congrFun hb p)
      have hVal (x : Spatial) : v b x = d.value j x - d.value k x := by
        apply PiLp.ext
        intro i
        change coef b.val i x = coef (a j).val i x - coef (a k).val i x
        by_cases hx : x ∈ Metric.ball (0 : Spatial) Fq.r
        · simp only [coef, ite_eq_left hx]
          have hbAt : b.val (c.symm (z x)) =
              (a j).val (c.symm (z x)) - (a k).val (c.symm (z x)) :=
            congrFun hb (c.symm (z x))
          rw [hbAt, smul_sub, sub_apply]
        · simp only [coef, ite_eq_right hx, sub_self]
      have hPoint (p : P) (hp : p ∈ U₀ q) :
          ‖physical j k p‖ ≤ C * ‖d.value j (coord p) - d.value k (coord p)‖ := by
        rw [← hRead p, ← hVal (coord p)]
        exact (hRowsAt b).2.1 p hp
      exact regular_energy_from_actual_pullback μ (U₀ q) big (Metric.ball 0 Fq.r)
        hMeas₀ (subset_closure.trans hWithin) Metric.isOpen_ball.measurableSet coord hCoordAE
        ρ Fq.M C hM hC.le hρ hMap (physical j k) (fun w => d.value j w - d.value k w)
        (hPhysical j k) ((hv j).sub (hv k)) hPoint
    choose dAxis hAxisBound using hAxisFamily
    choose dReg cReg _hRegNonneg hRegBound using hRegFamily
    let family : A ⊕ Q → SpatialSequence := Sum.elim dAxis dReg
    let seq := fun (i : (A ⊕ Q) × Fin 3) => (family i.1).scalar i.2
    obtain ⟨φ, hφ, hCauchy⟩ := finite_simultaneous_subsequence seq (by
      intro i ψ _
      let d := family i.1
      let f := fun j x => d.value (ψ j) x i.2
      let hf := fun j => coord_memLp (d.memValue (ψ j)) i.2
      choose hd hDeriv using fun j => d.scalar_bound i.2 (ψ j)
      obtain ⟨C, hC⟩ := d.bounded
      obtain ⟨τ, v, hτ, hLim⟩ :=
        CompactlySupportedSpatialCoefficientsHaveTheirActualRellichSubsequence.compactly_supported_spatial_coefficients_have_their_actual_rellich_subsequence
          d.support d.isCompact f (fun j => ⟨(contDiff_piLp 2).1 (d.smooth (ψ j)) i.2,
            fun x hx => d.supported (ψ j) (fun h => hx (by
              change d.value (ψ j) x i.2 = 0
              rw [show d.value (ψ j) x = 0 from h]
              rfl))⟩)
          hf hd ⟨3*C, fun j => (hDeriv j).trans (mul_le_mul_of_nonneg_left (hC (ψ j)) (by norm_num))⟩
      exact ⟨τ, hτ, hLim.cauchySeq⟩)
    let energy (d : SpatialSequence) (m : ℕ × ℕ) :=
      ∫ w, ‖d.value (φ m.1) w - d.value (φ m.2) w‖^2 ∂(volume : Measure Spatial)
    have hEnergy (i : A ⊕ Q) : Tendsto (energy (family i)) atTop (𝓝 0) := by
      have hComp (k : Fin 3) :
          Tendsto (fun m : ℕ × ℕ =>
            ‖(family i).scalar k (φ m.1) - (family i).scalar k (φ m.2)‖^2) atTop (𝓝 0) := by
        have hh := cauchySeq_iff_tendsto_dist_atTop_0.mp (hCauchy (i,k))
        simpa only [seq, dist_eq_norm, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh.pow 2
      have ht := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) (fun k _ => hComp k)
      simpa only [energy, SpatialSequence.energy_eq, Finset.sum_const_zero] using ht
    let upper (m : ℕ × ℕ) :=
      (∑ c : A, energy (dAxis c) m) + (∑ q : Q, cReg q * energy (dReg q) m)
    have hUpper : Tendsto upper atTop (𝓝 0) := by
      have hA (c : A) : Tendsto (energy (dAxis c)) atTop (𝓝 0) := hEnergy (Sum.inl c)
      have hQ (q : Q) : Tendsto (fun m => cReg q * energy (dReg q) m) atTop (𝓝 0) := by
        have hq : Tendsto (energy (dReg q)) atTop (𝓝 0) := hEnergy (Sum.inr q)
        simpa only [mul_zero] using hq.const_mul (cReg q)
      simpa only [upper, Finset.sum_const_zero, add_zero] using
        (tendsto_finsetSum Finset.univ (fun c _ => hA c)).add
          (tendsto_finsetSum Finset.univ (fun q _ => hQ q))
    let u := fun j => value (inGraph (a (φ j)))
    have hPoint (m : ℕ × ℕ) : ‖u m.1 - u m.2‖^2 ≤ upper m := by
      let j := φ m.1
      let k := φ m.2
      have hInt := (hPhysical j k).integrable_norm_pow (p := 2) (by decide)
      have hVal : ‖u m.1 - u m.2‖^2 = ∫ p, ‖physical j k p‖^2 ∂μ := by
        have hh := toLp_sq_norm_integral ((a j).property.2.2.1.sub (a k).property.2.2.1)
        rw [MemLp.toLp_sub (a j).property.2.2.1 (a k).property.2.2.1] at hh
        exact hh
      rw [hVal]
      exact (finite_cover_integral_bound μ U U₀ hUMeas hVMeas hCoverActual
        (fun p => ‖physical j k p‖^2) hInt (fun _ => sq_nonneg _)).trans
        (add_le_add (Finset.sum_le_sum fun c _ => hAxisBound c j k)
          (Finset.sum_le_sum fun q _ => hRegBound q j k))
    have hSq : Tendsto (fun m : ℕ × ℕ => ‖u m.1 - u m.2‖^2) atTop (𝓝 0) :=
      squeeze_zero (fun _ => sq_nonneg _) hPoint hUpper
    obtain ⟨v, hLim⟩ := cauchySeq_tendsto_of_complete (cauchy_of_squared_distance u hSq)
    exact ⟨φ, v, hφ, hLim⟩
  exact compact_of_bounded_dense_sequence value inGraph hDense hValueDist hCoreSequence

end KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasItsActualCompactValueProjection
