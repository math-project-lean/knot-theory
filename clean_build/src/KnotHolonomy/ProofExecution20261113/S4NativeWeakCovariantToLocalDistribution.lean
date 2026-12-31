import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
import KnotHolonomy.ProofExecution20261113.S4NativeWeakCovariantGraph
import KnotHolonomy.ProofExecution20261113.S4TwistedChartCompactTests
import KnotHolonomy.ProofExecution20261113.S4ExtendingCoordinateVectorTests
import KnotHolonomy.ProofExecution20261113.S4NativeWeakCovariantArbitraryTests
import KnotHolonomy.ProofExecution20261113.S4NativeLocalSobolevCoordinatesL2
import KnotHolonomy.ProofExecution20261113.S4TwistedStereographicCovariantDerivatives
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section

open scoped _root_.Topology ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativeWeakCovariantToLocalDistribution

open Set
open Bundle
open Manifold
open Module
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open Function
open MeasureTheory
open Filter
open KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
open scoped BigOperators
open scoped Manifold
open scoped ContDiff
open scoped TensorProduct
open scoped InnerProductSpace
open scoped MeasureTheory
open scoped ENNReal
open scoped Topology
open scoped Bundle
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

universe u

private abbrev S4 := S4StereographicMetric.S4
private abbrev E4 := S4StereographicMetric.E4
private abbrev Column := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Column
private abbrev roundMeasure := S4RoundVolume.roundVolume
private abbrev lebesgue : Measure E4 := volume
private abbrev density (x : E4) : ℝ := conformalFactor x ^ 4

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B263:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7205eefccbbb_B263_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B263" then
    IO.FS.withFile "B263_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem density_positive (x : E4) : 0 < density x :=
  pow_pos (conformalFactor_positive x) 4

private theorem density_smooth : ContDiff ℝ ∞ density := by
  have hden : ContDiff ℝ ∞ denominator := contDiff_const.add (contDiff_norm_sq ℝ)
  exact (contDiff_const.div hden (fun x => ne_of_gt (denominator_positive x))).pow 4

private theorem sphereMap_injective (c : Bool) : Function.Injective (sphereMap c) := by
  cases c
  · intro x y h
    have h' := congrArg RoundS4CyclicGeometry.chartZeroOPH h
    rw [← congrFun S4StereographicTransitionPositive.actual_chart_transition.1 x,
      ← congrFun S4StereographicTransitionPositive.actual_chart_transition.1 y,
      RoundS4CyclicGeometry.chartZero_inverse, RoundS4CyclicGeometry.chartZero_inverse] at h'
    exact h'
  · intro x y h
    have h' := congrArg RoundS4CyclicGeometry.chartInfinityOPH h
    rw [← congrFun S4StereographicTransitionPositive.actual_chart_transition.2.1 x,
      ← congrFun S4StereographicTransitionPositive.actual_chart_transition.2.1 y,
      RoundS4CyclicGeometry.chartInfinity_inverse, RoundS4CyclicGeometry.chartInfinity_inverse] at h'
    exact h'

private theorem complex_integral_in_chart (c : Bool) (f : S4 → ℂ)
    (hf : Integrable f roundMeasure) :
    (∫ p : S4, f p ∂roundMeasure) =
      ∫ x : E4, density x • f (sphereMap c x) ∂lebesgue := by
  have hmap : roundMeasure = Measure.map (sphereMap c) (lebesgue.withDensity S4RoundVolume.density) :=
    (S4OutwardRoundVolumeMeasure.roundVolume_stereographic_integral c).1
  have hmeas := (sphereMap_smooth c ∞).continuous.measurable
  have hfMeas := hf.aestronglyMeasurable
  rw [hmap] at hfMeas ⊢
  rw [integral_map hmeas.aemeasurable hfMeas]
  have hfinite : ∀ᵐ x : E4 ∂lebesgue, S4RoundVolume.density x < (⊤ : ℝ≥0∞) :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul S4RoundVolume.density_measurable hfinite]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change (ENNReal.ofReal (density x)).toReal • f (sphereMap c x) = _
    rw [ENNReal.toReal_ofReal (density_positive x).le]

private def connectionAction (coeff : Column → Coordinates) (z : Coordinates) : Coordinates :=
  ∑ k : Column, z k • coeff k

private theorem connectionAction_real_smul (coeff : Column → Coordinates)
    (r : ℝ) (z : Coordinates) :
    r • connectionAction coeff z = connectionAction coeff (r • z) := by
  simp only [connectionAction, Finset.smul_sum, PiLp.smul_apply, smul_assoc]

private theorem connectionAction_inner_skew (coeff : Column → Coordinates)
    (h : ∀ j k : Column, star (coeff j k) + coeff k j = 0) (z v : Coordinates) :
    inner ℂ (connectionAction coeff z) v = -inner ℂ z (connectionAction coeff v) := by
  have hentry (j k : Column) : star (coeff j k) = -coeff k j :=
    eq_neg_iff_add_eq_zero.mpr (h j k)
  have hleft : inner ℂ (connectionAction coeff z) v =
      ∑ j : Column, ∑ k : Column, star (z j) * v k * star (coeff j k) := by
    rw [connectionAction, sum_inner]
    simp only [inner_smul_left, PiLp.inner_apply,
      RCLike.inner_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    simp only [starRingEnd_apply] <;> ring
  have hright : inner ℂ z (connectionAction coeff v) =
      ∑ j : Column, ∑ k : Column, star (z j) * v k * coeff k j := by
    rw [connectionAction, inner_sum]
    simp only [inner_smul_right, PiLp.inner_apply,
      RCLike.inner_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    simp only [starRingEnd_apply] <;> ring
  rw [hleft, hright, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [hentry, mul_neg]

private theorem inner_real_smul_right (u v : Coordinates) (r : ℝ) :
    inner ℂ u (r • v) = r • inner ℂ u v := by
  simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ)] using
    (inner_smul_real_right (𝕜 := ℂ) u v r)

private theorem action_memLp {K : Set E4} (hK : IsCompact K)
    {f : E4 → Coordinates} (hf : MemLp f 2 (lebesgue.restrict K))
    {coeff : Column → E4 → Coordinates} (hc : ∀ j : Column, ContinuousOn (coeff j) K) :
    MemLp (fun x => connectionAction (fun j => coeff j x) (f x)) 2 (lebesgue.restrict K) := by
  unfold connectionAction
  apply memLp_finsetSum Finset.univ
  intro j _
  have hcomponent : MemLp (fun x => f x j) 2 (lebesgue.restrict K) :=
    let L : Coordinates →L[ℂ] ℂ := EuclideanSpace.proj j
    L.comp_memLp' hf
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc j)
  have htop : MemLp (coeff j) (⊤ : ℝ≥0∞) (lebesgue.restrict K) :=
    memLp_top_of_bound ((hc j).aestronglyMeasurable hK.isClosed.measurableSet) C (by
      filter_upwards [self_mem_ae_restrict hK.isClosed.measurableSet] with x hx
      exact hC x hx)
  exact hcomponent.smul htop

private theorem integrable_supported_inner {K : Set E4} {f g : E4 → Coordinates}
    (hf : MemLp f 2 (lebesgue.restrict K)) (hg : MemLp g 2 (lebesgue.restrict K))
    (hzero : ∀ x : E4, x ∉ K → g x = 0) :
    Integrable (fun x => inner ℂ (f x) (g x)) lebesgue := by
  have hsupp : Function.support (fun x => inner ℂ (f x) (g x)) ⊆ K := by
    intro x hx
    by_contra hn
    exact hx (by simp [hzero x hn])
  apply (integrableOn_iff_integrable_of_support_subset hsupp).mp
  have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)
  apply hi.congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

run_cmd recordBoundary "DENSITY_L2_AND_SKEW_END"

section NativeCoordinates

variable {V : S4 → Type u}
  [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
  [∀ p, InnerProductSpace ℂ (V p)] [∀ p, IsScalarTower ℝ ℂ (V p)]
  [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
  [FiberBundle TensorModel V] [VectorBundle ℝ TensorModel V]
  [ContMDiffVectorBundle ∞ TensorModel V (𝓡 4)]

private def frameCoordinates (column : Column → (p : S4) → V p) (p : S4) :
    V p →ₗ[ℂ] Coordinates :=
  (WithLp.linearEquiv 2 ℂ (Column → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi fun k => (innerSL ℂ (column k p)).toLinearMap)

private theorem frameCoordinates_inner (column : Column → (p : S4) → V p) (p : S4)
    (hReconstruct : ∀ z : V p, (∑ k : Column, inner ℂ (column k p) z • column k p) = z)
    (z v : V p) :
    inner ℂ (frameCoordinates column p z) (frameCoordinates column p v) = inner ℂ z v := by
  calc
    _ = ∑ k : Column, inner ℂ (column k p) v * inner ℂ z (column k p) := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro k _
      change inner ℂ (inner ℂ (column k p) z) (inner ℂ (column k p) v) =
        inner ℂ (column k p) v * inner ℂ z (column k p)
      rw [RCLike.inner_apply, inner_conj_symm]
    _ = inner ℂ z (∑ k : Column, inner ℂ (column k p) v • column k p) := by
      simp only [inner_sum, inner_smul_right]
    _ = _ := congrArg (inner ℂ z) (hReconstruct v)

private abbrev SmoothSection (s : (p : S4) → V p) : Prop :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun p => Bundle.TotalSpace.mk' TensorModel p (s p))

private abbrev chartCoordinates (column : Column → (p : S4) → V p) (c : Bool)
    (s : (p : S4) → V p) (x : E4) : Coordinates :=
  frameCoordinates column (sphereMap c x) (s (sphereMap c x))

private abbrev chartDirection (c : Bool) (i : Fin 4) (x : E4) :=
  nativeTangent c x (basis i)

private abbrev chartCoefficients (D : CovariantDerivative (𝓡 4) TensorModel V)
    (column : Column → (p : S4) → V p) (c : Bool) (i : Fin 4) (k : Column) (x : E4) :
    Coordinates :=
  frameCoordinates column (sphereMap c x)
    (D (column k) (sphereMap c x) (chartDirection c i x))

private abbrev adjointTest (D : CovariantDerivative (𝓡 4) TensorModel V)
    (Y : (p : S4) → TangentSpace (𝓡 4) p) (τ : (p : S4) → V p) (p : S4) : V p :=
  (-S4RoundWeightedDivergence.roundDivergence Y p) • τ p - D τ p (Y p)

private theorem native_local_test
    (D : CovariantDerivative (𝓡 4) TensorModel V) (U : Set S4) (hU : IsOpen U)
    (column : Column → (p : S4) → V p) (c : Bool) (i : Fin 4)
    (s : (p : S4) → V p) (j : (p : S4) → TangentSpace (𝓡 4) p →L[ℝ] V p)
    (hFrame : ∀ (p : S4), p ∈ U → Orthonormal ℂ (fun k => column k p) ∧
      ∀ z : V p, (∑ k : Column, inner ℂ (column k p) z • column k p) = z)
    (hLocalLp : ∀ K : Set E4, IsCompact K → K ⊆ sphereMap c ⁻¹' U →
      MemLp (chartCoordinates column c s) 2 (lebesgue.restrict K) ∧
      MemLp (fun x => frameCoordinates column (sphereMap c x)
        (j (sphereMap c x) (chartDirection c i x))) 2 (lebesgue.restrict K))
    (hCoeff : ∀ k : Column, ContDiffOn ℝ ∞ (chartCoefficients D column c i k) (sphereMap c ⁻¹' U))
    (hSkew : ∀ x : E4, x ∈ sphereMap c ⁻¹' U → ∀ k l : Column,
      star (chartCoefficients D column c i k x l) + chartCoefficients D column c i l x k = 0)
    (hFormula : ∀ τ : (p : S4) → V p, SmoothSection τ →
      ∀ x : E4, x ∈ sphereMap c ⁻¹' U →
        frameCoordinates column (sphereMap c x) (D τ (sphereMap c x) (chartDirection c i x)) =
          fderiv ℝ (chartCoordinates column c τ) x (basis i) +
            connectionAction (fun k => chartCoefficients D column c i k x)
              (chartCoordinates column c τ x))
    (hTest : ∀ ψ : E4 → Coordinates, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ sphereMap c ⁻¹' U →
      ∃ τ : (p : S4) → V p, SmoothSection τ ∧
        (∀ x : E4, τ (sphereMap c x) = ∑ k : Column, ψ x k • column k (sphereMap c x)) ∧
        (∀ p : S4, p ∉ sphereMap c '' tsupport ψ → τ p = 0))
    (hWeak : ∀ (Y : (p : S4) → TangentSpace (𝓡 4) p) (τ : (p : S4) → V p),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun p => Bundle.TotalSpace.mk' E4 p (Y p)) →
      SmoothSection τ →
      Integrable (fun p : S4 => inner ℂ (j p (Y p)) (τ p)) roundMeasure ∧
      Integrable (fun p : S4 => inner ℂ (s p) (adjointTest D Y τ p)) roundMeasure ∧
      (∫ p : S4, inner ℂ (j p (Y p)) (τ p) ∂roundMeasure) =
        ∫ p : S4, inner ℂ (s p) (adjointTest D Y τ p) ∂roundMeasure) :
    let O := sphereMap c ⁻¹' U
    let f := chartCoordinates column c s
    let g := fun x => frameCoordinates column (sphereMap c x) (j (sphereMap c x) (chartDirection c i x))
    let coeff := chartCoefficients D column c i
    let w := fun x => g x - connectionAction (fun k => coeff k x) (f x)
    (∀ K : Set E4, IsCompact K → K ⊆ O →
      MemLp f 2 (lebesgue.restrict K) ∧ MemLp w 2 (lebesgue.restrict K)) ∧
    (∀ φ : E4 → Coordinates, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun x : E4 => inner ℂ (w x) (φ x)) lebesgue ∧
      Integrable (fun x : E4 => inner ℂ (f x) (fderiv ℝ φ x (basis i))) lebesgue ∧
      (∫ x : E4, inner ℂ (w x) (φ x) ∂lebesgue) =
        -(∫ x : E4, inner ℂ (f x) (fderiv ℝ φ x (basis i)) ∂lebesgue)) := by
  intro O f g coeff w
  let Γ (x : E4) := connectionAction (fun k => coeff k x)
  have hOpen : IsOpen O := hU.preimage (sphereMap_smooth c ∞).continuous
  have hΓLp {K : Set E4} (hK : IsCompact K) (hKO : K ⊆ O) :
      MemLp (fun x => Γ x (f x)) 2 (lebesgue.restrict K) :=
    action_memLp (coeff := coeff) hK (hLocalLp K hK hKO).1
      (fun k => (hCoeff k).continuousOn.mono hKO)
  have hWLp (K : Set E4) (hK : IsCompact K) (hKO : K ⊆ O) :
      MemLp f 2 (lebesgue.restrict K) ∧ MemLp w 2 (lebesgue.restrict K) :=
    let h := hLocalLp K hK hKO
    ⟨h.1, h.2.sub (hΓLp hK hKO)⟩
  refine ⟨hWLp, ?_⟩
  intro φ hφ hφCompact hφO
  let K := tsupport φ
  have hK : IsCompact K := hφCompact
  let dφ (x : E4) := fderiv ℝ φ x (basis i)
  have hφzero (x : E4) (hx : x ∉ K) : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hdφzero (x : E4) (hx : x ∉ K) : dφ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hx (tsupport_fderiv_apply_subset ℝ (basis i) hm))
  have hφLp : MemLp φ 2 (lebesgue.restrict K) :=
    hφ.continuous.memLp_of_hasCompactSupport hφCompact
  have hdφCont : Continuous dφ :=
    (hφ.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const
  have hdφLp : MemLp dφ 2 (lebesgue.restrict K) :=
    hdφCont.memLp_of_hasCompactSupport (hφCompact.fderiv_apply ℝ (basis i))
  have hPairW := integrable_supported_inner (hWLp K hK hφO).2 hφLp hφzero
  have hPairD := integrable_supported_inner (hWLp K hK hφO).1 hdφLp hdφzero
  have hPairG := integrable_supported_inner (hLocalLp K hK hφO).2 hφLp hφzero
  have hPairΓ := integrable_supported_inner (hΓLp hK hφO) hφLp hφzero
  refine ⟨hPairW, hPairD, ?_⟩
  let η (x : E4) := (density x)⁻¹ • φ x
  have hη : ContDiff ℝ ∞ η := by
    have hinv : ContDiff ℝ ∞ (fun x : E4 => (density x)⁻¹) :=
      density_smooth.inv (fun x => ne_of_gt (density_positive x))
    exact hinv.smul hφ
  have hηSupport : tsupport η ⊆ K :=
    tsupport_smul_subset_right (fun x : E4 => (density x)⁻¹) φ
  have hηCompact : HasCompactSupport η := hK.of_isClosed_subset (isClosed_tsupport η) hηSupport
  have hScale (x : E4) : density x • η x = φ x := by
    change density x • ((density x)⁻¹ • φ x) = _
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (density_positive x)), one_smul]
  have hProduct (x : E4) : density x • fderiv ℝ η x (basis i) +
      fderiv ℝ density x (basis i) • η x = dφ x := by
    have h := congrArg (fun a : E4 → Coordinates => fderiv ℝ a x (basis i)) (funext hScale)
    change fderiv ℝ (fun y => density y • η y) x (basis i) = dφ x at h
    rw [fderiv_fun_smul ((density_smooth.differentiable (by simp)) x)
      ((hη.differentiable (by simp)) x)] at h
    simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply] using h
  obtain ⟨τ, hτ, hτReconstruct, hτOff⟩ := hTest η hη hηCompact (hηSupport.trans hφO)
  obtain ⟨Y, W, hY, hW, hKW, _, _, hYOn⟩ :=
    S4ExtendingCoordinateVectorTests.exists_global_coordinate_direction_near_compact c K O hK hOpen hφO i
  let Q := sphereMap c '' K
  have hQ : IsClosed Q := (hK.image (sphereMap_smooth c ∞).continuous).isClosed
  have hZeroSection : SmoothSection (0 : (p : S4) → V p) :=
    Bundle.contMDiff_zeroSection ℝ V
  have hZero (p : S4) (hp : p ∉ Q) : τ p = 0 :=
    hτOff p (fun hh => hp (Set.image_mono hηSupport hh))
  have hDZero (p : S4) (hp : p ∉ Q) :
      D τ p = (0 : TangentSpace (𝓡 4) p →L[ℝ] V p) := by
    have hgerm : ∀ᶠ q in 𝓝 p, τ q = (0 : (r : S4) → V r) q :=
      by
        filter_upwards [hQ.isOpen_compl.mem_nhds hp] with q hq
        exact hZero q hq
    have hEq := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hτ p).mdifferentiableAt (by simp))
      ((hZeroSection p).mdifferentiableAt (by simp)) Filter.univ_mem hgerm
    simpa only [D.zero, Pi.zero_apply] using hEq
  have hOutside (x : E4) (hx : x ∉ K) : sphereMap c x ∉ Q := by
    rintro ⟨y, hy, hxy⟩
    exact hx ((sphereMap_injective c hxy) ▸ hy)
  have hTestCoord (x : E4) (hx : x ∈ O) : chartCoordinates column c τ x = η x := by
    change frameCoordinates column (sphereMap c x) (τ (sphereMap c x)) = η x
    rw [hτReconstruct x]
    apply PiLp.ext
    intro k
    exact (hFrame (sphereMap c x) hx).1.inner_right_fintype (fun l => η x l) k
  have hAdjScale (x : E4) (hx : x ∈ K) :
      density x • frameCoordinates column (sphereMap c x)
        (adjointTest D Y τ (sphereMap c x)) = -(dφ x + Γ x (φ x)) := by
    have ho := hφO hx
    obtain ⟨hYeq, hDiv⟩ := hYOn x (hKW hx)
    have hGerm : chartCoordinates column c τ =ᶠ[𝓝 x] η :=
      by
        filter_upwards [hOpen.mem_nhds ho] with y hy
        exact hTestCoord y hy
    have hDTest := hFormula τ hτ x ho
    rw [hGerm.fderiv_eq (𝕜 := ℝ), hTestCoord x ho] at hDTest
    change frameCoordinates column (sphereMap c x)
      (D τ (sphereMap c x) (chartDirection c i x)) =
        fderiv ℝ η x (basis i) + Γ x (η x) at hDTest
    have hCoord :
        frameCoordinates column (sphereMap c x) (adjointTest D Y τ (sphereMap c x)) =
          (-S4RoundWeightedDivergence.roundDivergence Y (sphereMap c x)) • η x -
            (fderiv ℝ η x (basis i) + Γ x (η x)) := by
      unfold adjointTest
      rw [map_sub, LinearMap.map_smul_of_tower, hYeq, hDTest]
      change _ • chartCoordinates column c τ x - _ = _
      rw [hTestCoord x ho]
    change density x * S4RoundWeightedDivergence.roundDivergence Y (sphereMap c x) =
      fderiv ℝ density x (basis i) at hDiv
    have hΓScale : density x • Γ x (η x) = Γ x (density x • η x) :=
      connectionAction_real_smul (fun k => coeff k x) (density x) (η x)
    calc
      _ = -((density x * S4RoundWeightedDivergence.roundDivergence Y (sphereMap c x)) • η x) -
          (density x • fderiv ℝ η x (basis i) + Γ x (density x • η x)) := by
        rw [hCoord, smul_sub, smul_add, smul_smul, mul_neg, neg_smul]
        rw [hΓScale]
      _ = -(dφ x + Γ x (φ x)) := by
        rw [hDiv, hScale x, ← hProduct x]
        abel
  obtain ⟨hIntLeft, hIntRight, hWeakEq⟩ := hWeak Y τ hY hτ
  rw [complex_integral_in_chart c _ hIntLeft, complex_integral_in_chart c _ hIntRight] at hWeakEq
  have hLeft (x : E4) :
      density x • inner ℂ (j (sphereMap c x) (Y (sphereMap c x))) (τ (sphereMap c x)) =
        inner ℂ (g x) (φ x) := by
    by_cases hx : x ∈ K
    · have hYeq := (hYOn x (hKW hx)).1
      rw [hYeq]
      have hp := hφO hx
      rw [← frameCoordinates_inner column (sphereMap c x) (hFrame (sphereMap c x) hp).2]
      change density x • inner ℂ (g x) (chartCoordinates column c τ x) = _
      rw [hTestCoord x hp, ← inner_real_smul_right, hScale]
    · simp only [hZero _ (hOutside x hx), hφzero x hx, inner_zero_right, smul_zero]
  have hRight (x : E4) :
      density x • inner ℂ (s (sphereMap c x)) (adjointTest D Y τ (sphereMap c x)) =
        inner ℂ (Γ x (f x)) (φ x) - inner ℂ (f x) (dφ x) := by
    by_cases hx : x ∈ K
    · have hp := hφO hx
      rw [← frameCoordinates_inner column (sphereMap c x) (hFrame (sphereMap c x) hp).2]
      change density x • inner ℂ (f x)
        (frameCoordinates column (sphereMap c x) (adjointTest D Y τ (sphereMap c x))) = _
      rw [← inner_real_smul_right, hAdjScale x hx, inner_neg_right, inner_add_right]
      have hsk := connectionAction_inner_skew (fun k => coeff k x) (hSkew x hp) (f x) (φ x)
      change inner ℂ (Γ x (f x)) (φ x) = -inner ℂ (f x) (Γ x (φ x)) at hsk
      rw [hsk]
      ring
    · have hAdjZero : adjointTest D Y τ (sphereMap c x) = 0 := by
        simp only [adjointTest, hZero _ (hOutside x hx), hDZero _ (hOutside x hx),
          smul_zero, ContinuousLinearMap.zero_apply, sub_self]
      simp only [hAdjZero, hφzero x hx, hdφzero x hx, inner_zero_right, smul_zero, sub_self]
  have hEq :
      (∫ x : E4, inner ℂ (g x) (φ x) ∂lebesgue) =
        (∫ x : E4, inner ℂ (Γ x (f x)) (φ x) ∂lebesgue) -
          (∫ x : E4, inner ℂ (f x) (dφ x) ∂lebesgue) := by
    simpa only [hLeft, hRight, integral_sub hPairΓ hPairD] using hWeakEq
  change (∫ x : E4, inner ℂ (g x - Γ x (f x)) (φ x) ∂lebesgue) =
    -(∫ x : E4, inner ℂ (f x) (dφ x) ∂lebesgue)
  calc
    _ = ∫ x : E4, (inner ℂ (g x) (φ x) - inner ℂ (Γ x (f x)) (φ x)) ∂lebesgue := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => inner_sub_left _ _ _)
    _ = _ := by
      rw [integral_sub hPairG hPairΓ, hEq]
      abel

end NativeCoordinates

run_cmd recordBoundary "NATIVE_TEST_TO_EUCLIDEAN_INTEGRAL_END"

theorem native_weak_covariantPlus_implies_local_coordinate_distribution :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
      (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
    (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
    (∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
          inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
    let V := TwistedPlus E;
    let Sec := Quotient (roundL2SectionSetoid V);
    let Jet := Quotient (roundJetSetoid V TensorModel);
    let μ := S4RoundVolume.roundVolume;
    let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
    let X := fun (p : S4) (i : Fin 5) =>
      S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
    ∀ [gS : NormedAddCommGroup Sec] [gJ : NormedAddCommGroup Jet]
      [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Jet],
    letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ (n : ℕ),
      let C := EuclideanSpace ℂ (Fin n);
      ∀ (I : (p : S4) → V p →ₗᵢ[ℂ] C) (encode : Sec → Lp C 2 μ)
        (ev : Fin 5 → Jet →L[ℂ] Sec),
      (∀ s : RoundL2Raw V,
        (fun p : S4 => encode (Quotient.mk (roundL2SectionSetoid V) s) p) =ᵐ[μ]
          fun p : S4 => I p (s.1 p)) →
      (∀ s t : RoundL2Raw V,
        inner ℂ (Quotient.mk (roundL2SectionSetoid V) s)
          (Quotient.mk (roundL2SectionSetoid V) t) =
            ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) →
      (∀ (i : Fin 5) (j : RoundJetRaw V TensorModel), ∃ s : RoundL2Raw V,
        ev i (Quotient.mk (roundJetSetoid V TensorModel) j) =
          Quotient.mk (roundL2SectionSetoid V) s ∧
        ∀ᵐ p ∂μ, s.1 p = j.1 p (X p i)) →
      let G := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev;
      ∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
        (Quotient.mk (roundL2SectionSetoid V) s, Quotient.mk (roundJetSetoid V TensorModel) j) ∈ G →
      ∀ (a b : S4) (c : Bool),
        let U := S4LocalTwistedCharts.plusBase E a b;
        let O := sphereMap c ⁻¹' U;
        let e := S4LocalTwistedCharts.plusChart a;
        let B := Fin 2 × Fin 2;
        let M := EuclideanSpace ℂ B;
        let column := fun (k : B) (p : S4) =>
          (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ k.1)) ⊗ₜ[ℂ]
            (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b k.2 p);
        let coord := fun (p : S4) (z : V p) =>
          (WithLp.toLp 2 (fun k : B => inner ℂ (column k p) z) : M);
        let f := fun x : E4 => coord (sphereMap c x) (s.1 (sphereMap c x));
        ∀ i : Fin 4,
          let Y := fun x : E4 => nativeTangent c x (basis i);
          let g := fun x : E4 => coord (sphereMap c x) (j.1 (sphereMap c x) (Y x));
          let coeff := fun (k : B) (x : E4) =>
            coord (sphereMap c x) (D (column k) (sphereMap c x) (Y x));
          let w := fun x : E4 => g x - ∑ k : B, f x k • coeff k x;
          (∀ K : Set E4, IsCompact K → K ⊆ O →
            MemLp f 2 ((volume : Measure E4).restrict K) ∧
            MemLp w 2 ((volume : Measure E4).restrict K)) ∧
          (∀ φ : E4 → M, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
            Integrable (fun x : E4 => inner ℂ (w x) (φ x)) (volume : Measure E4) ∧
            Integrable (fun x : E4 => inner ℂ (f x) (fderiv ℝ φ x (basis i))) (volume : Measure E4) ∧
            (∫ x : E4, inner ℂ (w x) (φ x) ∂(volume : Measure E4)) =
              -(∫ x : E4, inner ℂ (f x) (fderiv ℝ φ x (basis i)) ∂(volume : Measure E4))) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  intro hA hComplex hMetric
  dsimp only
  intro gS gJ sInner jInner
  let V := TwistedPlus E
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  letI : TopologicalSpace (Quotient (roundL2SectionSetoid V)) :=
    gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace (Quotient (roundJetSetoid V TensorModel)) :=
    gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro n I encode ev hEncode hInner hEval s j hG a b c i
  let μ := S4RoundVolume.roundVolume
  let X (p : S4) (i : Fin 5) := S4NativeProjectedConnection.tangentProjection p
    (EuclideanSpace.single i (1 : ℝ))
  let U := S4LocalTwistedCharts.plusBase E a b
  let column (k : Column) (p : S4) : V p :=
    ((S4LocalTwistedCharts.plusChart a).symmL ℂ p
      (EuclideanSpace.basisFun (Fin 2) ℂ k.1)) ⊗ₜ[ℂ]
        S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b k.2 p
  have hFrame := S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b
  have hRepresentatives (k : Fin 5) : ∃ r : RoundL2Raw V, ∀ᵐ p ∂μ, r.1 p = j.1 p (X p k) := by
    obtain ⟨r, _, hr⟩ := hEval k j
    exact ⟨r, hr⟩
  have hLocal := S4NativeLocalSobolevCoordinatesL2.nativePlus_chart_section_and_jet_memLp_on_compact
    E s j hRepresentatives a b c
  have hCov := S4TwistedStereographicCovariantDerivatives.twistedPlus_stereographic_covariant_derivative
    E A hA hComplex hMetric a b c
  have hWeak := S4NativeWeakCovariantArbitraryTests.native_weak_covariantPlus_arbitrary_smooth_tests
    E A hA hComplex hMetric n I encode ev hEncode hInner hEval s j hG
  refine native_local_test D U (S4LocalTwistedCharts.plus_base_open E a b) column c i s.1 j.1
    (fun p hp => ⟨(hFrame.2 p hp).1, fun z => ((hFrame.2 p hp).2 z).1⟩)
    (fun K hK hKO => ⟨(hLocal K hK hKO).1, (hLocal K hK hKO).2 i⟩)
    (hCov.1 i) (hCov.2.1 i) ?_
    (S4TwistedChartCompactTests.twistedPlus_global_compact_chart_test E a b c) hWeak
  intro τ hτ x hx
  exact (hCov.2.2 τ hτ.contMDiffOn).2 i x hx


run_cmd recordBoundary "PLUS_NATIVE_TO_LOCAL_END"

theorem native_weak_covariantMinus_implies_local_coordinate_distribution :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
      (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
    (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
    (∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
          inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
    let V := TwistedMinus E;
    let Sec := Quotient (roundL2SectionSetoid V);
    let Jet := Quotient (roundJetSetoid V TensorModel);
    let μ := S4RoundVolume.roundVolume;
    let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
    let X := fun (p : S4) (i : Fin 5) =>
      S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
    ∀ [gS : NormedAddCommGroup Sec] [gJ : NormedAddCommGroup Jet]
      [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Jet],
    letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ (n : ℕ),
      let C := EuclideanSpace ℂ (Fin n);
      ∀ (I : (p : S4) → V p →ₗᵢ[ℂ] C) (encode : Sec → Lp C 2 μ)
        (ev : Fin 5 → Jet →L[ℂ] Sec),
      (∀ s : RoundL2Raw V,
        (fun p : S4 => encode (Quotient.mk (roundL2SectionSetoid V) s) p) =ᵐ[μ]
          fun p : S4 => I p (s.1 p)) →
      (∀ s t : RoundL2Raw V,
        inner ℂ (Quotient.mk (roundL2SectionSetoid V) s)
          (Quotient.mk (roundL2SectionSetoid V) t) =
            ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) →
      (∀ (i : Fin 5) (j : RoundJetRaw V TensorModel), ∃ s : RoundL2Raw V,
        ev i (Quotient.mk (roundJetSetoid V TensorModel) j) =
          Quotient.mk (roundL2SectionSetoid V) s ∧
        ∀ᵐ p ∂μ, s.1 p = j.1 p (X p i)) →
      let G := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev;
      ∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
        (Quotient.mk (roundL2SectionSetoid V) s, Quotient.mk (roundJetSetoid V TensorModel) j) ∈ G →
      ∀ (a b : S4) (c : Bool),
        let U := S4LocalTwistedCharts.minusBase E a b;
        let O := sphereMap c ⁻¹' U;
        let e := S4LocalTwistedCharts.minusChart a;
        let B := Fin 2 × Fin 2;
        let M := EuclideanSpace ℂ B;
        let column := fun (k : B) (p : S4) =>
          (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ k.1)) ⊗ₜ[ℂ]
            (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b k.2 p);
        let coord := fun (p : S4) (z : V p) =>
          (WithLp.toLp 2 (fun k : B => inner ℂ (column k p) z) : M);
        let f := fun x : E4 => coord (sphereMap c x) (s.1 (sphereMap c x));
        ∀ i : Fin 4,
          let Y := fun x : E4 => nativeTangent c x (basis i);
          let g := fun x : E4 => coord (sphereMap c x) (j.1 (sphereMap c x) (Y x));
          let coeff := fun (k : B) (x : E4) =>
            coord (sphereMap c x) (D (column k) (sphereMap c x) (Y x));
          let w := fun x : E4 => g x - ∑ k : B, f x k • coeff k x;
          (∀ K : Set E4, IsCompact K → K ⊆ O →
            MemLp f 2 ((volume : Measure E4).restrict K) ∧
            MemLp w 2 ((volume : Measure E4).restrict K)) ∧
          (∀ φ : E4 → M, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
            Integrable (fun x : E4 => inner ℂ (w x) (φ x)) (volume : Measure E4) ∧
            Integrable (fun x : E4 => inner ℂ (f x) (fderiv ℝ φ x (basis i))) (volume : Measure E4) ∧
            (∫ x : E4, inner ℂ (w x) (φ x) ∂(volume : Measure E4)) =
              -(∫ x : E4, inner ℂ (f x) (fderiv ℝ φ x (basis i)) ∂(volume : Measure E4))) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  intro hA hComplex hMetric
  dsimp only
  intro gS gJ sInner jInner
  let V := TwistedMinus E
  let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A
  letI : TopologicalSpace (Quotient (roundL2SectionSetoid V)) :=
    gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace (Quotient (roundJetSetoid V TensorModel)) :=
    gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro n I encode ev hEncode hInner hEval s j hG a b c i
  let μ := S4RoundVolume.roundVolume
  let X (p : S4) (i : Fin 5) := S4NativeProjectedConnection.tangentProjection p
    (EuclideanSpace.single i (1 : ℝ))
  let U := S4LocalTwistedCharts.minusBase E a b
  let column (k : Column) (p : S4) : V p :=
    ((S4LocalTwistedCharts.minusChart a).symmL ℂ p
      (EuclideanSpace.basisFun (Fin 2) ℂ k.1)) ⊗ₜ[ℂ]
        S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b k.2 p
  have hFrame := S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b
  have hRepresentatives (k : Fin 5) : ∃ r : RoundL2Raw V, ∀ᵐ p ∂μ, r.1 p = j.1 p (X p k) := by
    obtain ⟨r, _, hr⟩ := hEval k j
    exact ⟨r, hr⟩
  have hLocal := S4NativeLocalSobolevCoordinatesL2.nativeMinus_chart_section_and_jet_memLp_on_compact
    E s j hRepresentatives a b c
  have hCov := S4TwistedStereographicCovariantDerivatives.twistedMinus_stereographic_covariant_derivative
    E A hA hComplex hMetric a b c
  have hWeak := S4NativeWeakCovariantArbitraryTests.native_weak_covariantMinus_arbitrary_smooth_tests
    E A hA hComplex hMetric n I encode ev hEncode hInner hEval s j hG
  refine native_local_test D U (S4LocalTwistedCharts.minus_base_open E a b) column c i s.1 j.1
    (fun p hp => ⟨(hFrame.2 p hp).1, fun z => ((hFrame.2 p hp).2 z).1⟩)
    (fun K hK hKO => ⟨(hLocal K hK hKO).1, (hLocal K hK hKO).2 i⟩)
    (hCov.1 i) (hCov.2.1 i) ?_
    (S4TwistedChartCompactTests.twistedMinus_global_compact_chart_test E a b c) hWeak
  intro τ hτ x hx
  exact (hCov.2.2 τ hτ.contMDiffOn).2 i x hx


run_cmd recordBoundary "MINUS_NATIVE_TO_LOCAL_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeWeakCovariantToLocalDistribution
