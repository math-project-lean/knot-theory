import KnotHolonomy.ProofExecution20261113.S4TwistedStereographicDiracOperator
import KnotHolonomy.ProofExecution20261113.S4NativeCompactStereographicJetExtension
import KnotHolonomy.ProofExecution20261113.S4NativeDiracRadialCliffordAnticommutator
import KnotHolonomy.ProofExecution20261113.S4NativeHeatPhaseGradientAndDivergence
import KnotHolonomy.ProofExecution20261113.S4NativeNormalToProjectedDiracPhase
import KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates
import Mathlib.Analysis.Calculus.BumpFunction.Basic

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates
open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped Pointwise BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4NativePhysicalGaussianRadialTransport

universe u

private abbrev Sphere := S4StereographicMetric.S4
private abbrev Column := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Column
private abbrev Pair₄ := WithLp 2 (Coordinates × Coordinates)
private abbrev Op := Coordinates →L[ℂ] Coordinates
private abbrev basis₄ := S4StereographicMetric.basis
private abbrev chartDirection (c : Bool) (i : Fin 4) (y : E4) :=
  nativeTangent c y (basis₄ i)

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B654:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_99965a3b4ab7_B654_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B654" then
    IO.FS.withFile "B654_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private theorem basis_expansion (v : E4) : (∑ i : Fin 4, v i • basis₄ i) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis₄,
    S4StereographicMetric.basis] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private def nativeLinear (c : Bool) (y : E4) :
    E4 →L[ℝ] TangentSpace (𝓡 4) (sphereMap c y) :=
  (mfderiv 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) y).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap

private theorem native_expansion (c : Bool) (y v : E4) :
    (∑ i : Fin 4, v i • chartDirection c i y) = nativeTangent c y v := by
  change (∑ i : Fin 4, v i • nativeLinear c y (basis₄ i)) = nativeLinear c y v
  simp_rw [← map_smul]
  rw [← map_sum, basis_expansion]

private abbrev ambientColumn (p : Sphere) : TangentSpace (𝓡 4) p →L[ℝ] E5 :=
  mvfderiv (𝓡 4) ((↑) : Sphere → E5) p

private theorem physical_gradient_components (c : Bool) (y : E4)
    (φ : Sphere → ℝ) (W : (q : Sphere) → TangentSpace (𝓡 4) q)
    (hφ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) φ (sphereMap c y))
    (hGradient : ∀ v : TangentSpace (𝓡 4) (sphereMap c y),
      roundInner (sphereMap c y) (W (sphereMap c y)) v =
        mvfderiv (𝓡 4) φ (sphereMap c y) v) :
    (∑ i : Fin 4, fderiv ℝ (φ ∘ sphereMap c) y (basis₄ i) •
      ((conformalFactor y ^ 2)⁻¹ • chartDirection c i y)) = W (sphereMap c y) := by
  let u := roundChartVector c W y
  have hT : nativeTangent c y u = W (sphereMap c y) :=
    (roundChartVector_exact c W).2.1 y
  have hDiff : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) y :=
    (sphereMap_smooth c ∞).mdifferentiableAt (by simp)
  have hPartial (i : Fin 4) : fderiv ℝ (φ ∘ sphereMap c) y (basis₄ i) =
      conformalFactor y ^ 2 * u i := by
    have hChain := mvfderiv_comp_apply y hφ hDiff
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (basis₄ i))
    rw [mvfderiv_eq_fderiv] at hChain
    change fderiv ℝ (φ ∘ sphereMap c) y
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (basis₄ i))) =
        mvfderiv (𝓡 4) φ (sphereMap c y) (chartDirection c i y) at hChain
    rw [ContinuousLinearEquiv.apply_symm_apply] at hChain
    rw [hChain, ← hGradient, ← hT,
      (native_metric c y u (basis₄ i)).2.2]
    simp [basis₄, S4StereographicMetric.basis, EuclideanSpace.inner_single_right]
  calc
    _ = ∑ i : Fin 4, u i • chartDirection c i y := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hPartial, smul_smul]
      congr 1
      field_simp [(conformalFactor_positive y).ne']
    _ = _ := (native_expansion c y u).trans hT

private def physicalChart (c : Bool) (q : Sphere) : E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH q else RoundS4CyclicGeometry.chartZeroOPH q

private theorem phase_geometry (p₀ : Sphere) (e₀ : E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p₀ : E5))ᗮ) (ρ : ℝ)
    (hρ : 0 < ρ) (hHalf : ρ < Real.pi / 2) (c : Bool)
    (hCover : {q : Sphere | InnerProductGeometry.angle (p₀ : E5) (q : E5) < ρ} ⊆
      range (sphereMap c)) :
    let B := Metric.ball (0 : E4) ρ
    let d := fun q : Sphere => InnerProductGeometry.angle (p₀ : E5) (q : E5)
    let Cap := {q : Sphere | d q < ρ}
    let V := sphereMap c ⁻¹' Cap
    let φ := fun y : E4 => (d (sphereMap c y)) ^ 2 / 4
    let W := fun q : Sphere =>
      -((2 * Real.sinc (d q))⁻¹) • S4NativeProjectedConnection.tangentProjection q (p₀ : E5)
    let J := fun v : E4 => Real.sinc ‖v‖ ^ 3
    ∃ N : E4 → Sphere,
      (∀ x : E4, (N x : E5) = Real.cos ‖x‖ • (p₀ : E5) +
        Real.sinc ‖x‖ • ((e₀ x : (ℝ ∙ (p₀ : E5))ᗮ) : E5)) ∧
      let F := fun x : E4 => physicalChart c (N x)
      IsOpen V ∧ ContDiffOn ℝ ∞ F B ∧ F '' B = V ∧
      (∀ x ∈ B, sphereMap c (F x) = N x) ∧
      IsOpen Cap ∧
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun q : Sphere =>
        Bundle.TotalSpace.mk' E4 q (W q)) Cap ∧
      (∀ q ∈ Cap, ∀ u v : TangentSpace (𝓡 4) q,
        roundInner q u (S4NativeProjectedConnection.projectedConnection W q v) =
        roundInner q v (S4NativeProjectedConnection.projectedConnection W q u)) ∧
      ContDiffOn ℝ ∞ φ V ∧
      (∀ y ∈ V, (∑ i : Fin 4, fderiv ℝ φ y (basis₄ i) •
        ((conformalFactor y ^ 2)⁻¹ • chartDirection c i y)) = W (sphereMap c y)) ∧
      (∀ x ∈ B, (∑ i : Fin 4, (fderiv ℝ F x x) i • chartDirection c i (F x)) =
        (2 : ℝ) • W (N x)) ∧
      (∀ x ∈ B, S4RoundWeightedDivergence.roundDivergence W (N x) =
        2 + (2 * J x)⁻¹ * fderiv ℝ J x x) := by
  intro B d Cap V φ W J
  obtain ⟨N, hN, _, _, _, _, hBranch⟩ :=
    S4NativeNormalToProjectedDiracPhase.actual_round_normal_phase_transfers_to_the_physical_stereographic_symbol
      p₀ e₀ ρ hρ hHalf
  obtain ⟨hV, hF, hImage, hForward, _, _, _, _, _, hφ, _, _⟩ := hBranch c hCover
  obtain ⟨N', hN', _, _, hCap, _, _, hPhase, hW, hGradient, hHessian, hVelocity⟩ :=
    S4NativeHeatPhaseGradientAndDivergence.actual_round_heat_phase_has_its_symmetric_radial_gradient_and_exact_divergence
      p₀ e₀ ρ hρ hHalf
  have hSame : N' = N := funext fun x => Subtype.ext ((hN' x).trans (hN x).symm)
  rw [hSame] at hVelocity
  let F := fun x : E4 => physicalChart c (N x)
  have hCoord (x : E4) (hx : x ∈ B) : sphereMap c (F x) = N x := (hForward x hx).1
  have hGrad (y : E4) (hy : y ∈ V) :
      (∑ i : Fin 4, fderiv ℝ φ y (basis₄ i) •
        ((conformalFactor y ^ 2)⁻¹ • chartDirection c i y)) = W (sphereMap c y) := by
    let phase := fun q : Sphere => (d q) ^ 2 / 4
    have hAt : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) phase (sphereMap c y) :=
      ((hPhase.contMDiffAt (hCap.mem_nhds hy)).mdifferentiableAt (by simp))
    exact physical_gradient_components c y phase W hAt (hGradient (sphereMap c y) hy)
  have hRadial (x : E4) (hx : x ∈ B) :
      (∑ i : Fin 4, (fderiv ℝ F x x) i • chartDirection c i (F x)) =
        (2 : ℝ) • W (N x) := by
    let y := F x
    let D := fderiv ℝ F x
    have hGerm : (fun z : E4 => (N z : E5)) =ᶠ[𝓝 x] (fun z => sigma c (F z)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
      exact (congrArg (fun q : Sphere => (q : E5)) (hCoord z hz)).symm
    have hFAt := (hF.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
    have hChain : fderiv ℝ (fun z : E4 => (N z : E5)) x =
        (ambientDerivative c y).comp D :=
      hGerm.fderiv_eq.trans (((ambient_derivative c y).1).comp x hFAt.hasFDerivAt).fderiv
    have hHalfVelocity : ambientColumn (sphereMap c y) (W (sphereMap c y)) =
        ambientDerivative c y (D ((1 / 2 : ℝ) • x)) := by
      change S4NativeProjectedConnection.ambientField W (sphereMap c (F x)) = _
      rw [hCoord x hx, (hVelocity x hx).1, hChain]
      rfl
    have hTangent : nativeTangent c y (D x) = (2 : ℝ) • W (sphereMap c y) := by
      apply (injective_mvfderiv_subtypeVal_sphere (n := 4) (sphereMap c y))
      change ambientColumn (sphereMap c y) (nativeTangent c y (D x)) =
        ambientColumn (sphereMap c y) ((2 : ℝ) • W (sphereMap c y))
      rw [show ambientColumn (sphereMap c y) (nativeTangent c y (D x)) =
        ambientDerivative c y (D x) from (native_metric c y (D x) (D x)).1,
        map_smul, hHalfVelocity]
      simp only [map_smul, smul_smul]
      norm_num
    have hValue := (native_expansion c y (D x)).trans hTangent
    have hWval : (W (sphereMap c y) : E4) = (W (N x) : E4) :=
      congrArg (fun q : Sphere => (W q : E4)) (hCoord x hx)
    exact hValue.trans (congrArg (fun v : E4 => (2 : ℝ) • v) hWval)
  exact ⟨N, hN, hV, hF, hImage, hCoord, hCap, hW, hHessian, hφ, hGrad, hRadial,
    fun x hx => (hVelocity x hx).2⟩

run_cmd recordBoundary "SAME_B643_B645_NORMAL_MAP_RADIAL_VELOCITY_AND_DIVERGENCE"


private def componentPlus : Pair₄ →L[ℝ] Coordinates :=
  (ContinuousLinearMap.fst ℝ Coordinates Coordinates).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ Coordinates Coordinates).toContinuousLinearMap

private def componentMinus : Pair₄ →L[ℝ] Coordinates :=
  (ContinuousLinearMap.snd ℝ Coordinates Coordinates).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ Coordinates Coordinates).toContinuousLinearMap

private theorem pair_extensional {u v : Pair₄} (hp : componentPlus u = componentPlus v)
    (hm : componentMinus u = componentMinus v) : u = v := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ Coordinates Coordinates).injective
  exact Prod.ext hp hm

private theorem compact_extension_germ (V : Set E4) (hV : IsOpen V) (y : E4) (hy : y ∈ V)
    (f : E4 → Coordinates) (hf : ContDiffOn ℝ ∞ f V) :
    ∃ g : E4 → Coordinates, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ V ∧
      g =ᶠ[𝓝 y] f := by
  obtain ⟨R, hR, hBall⟩ := Metric.isOpen_iff.mp hV y hy
  let χ : ContDiffBump y := ⟨R / 4, R / 2, by linarith, by linarith⟩
  let g := fun x => χ x • f x
  have hχ : tsupport (χ : E4 → ℝ) ⊆ V := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by dsimp [χ]; linarith)).trans hBall
  have hSupp : tsupport g ⊆ tsupport (χ : E4 → ℝ) := tsupport_smul_subset_left _ _
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ V
    · exact χ.contDiff.contDiffAt.smul (hf.contDiffAt (hV.mem_nhds hx))
    · have hNot : x ∉ tsupport (χ : E4 → ℝ) := fun h => hx (hχ h)
      have hNear : g =ᶠ[𝓝 x] (fun _ => (0 : Coordinates)) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hNot] with z hz
        change χ z • f z = _
        rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hNear
  have hGerm : g =ᶠ[𝓝 y] f := by
    filter_upwards [χ.eventuallyEq_one] with x hx
    change χ x • f x = f x
    rw [show χ x = 1 from hx, one_smul]
  exact ⟨g, hg, χ.hasCompactSupport.smul_right, hSupp.trans hχ, hGerm⟩

private def coordinateMap {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (cols : Column → A) : A →ₗ[ℂ] Coordinates :=
  (WithLp.linearEquiv 2 ℂ (Column → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi (fun j : Column => (innerSL ℂ (cols j)).toLinearMap))

private def realLinearFromAffine {T U : Type*} [AddCommGroup T] [Module ℝ T]
    [AddCommGroup U] [Module ℝ U] (K : T → U)
    (h : ∀ (v w : T) (r : ℝ), K (v + r • w) = K v + r • K w) : T →ₗ[ℝ] U where
  toFun := K
  map_add' v w := by simpa only [one_smul] using h v w 1
  map_smul' r w := by
    have h0 : K 0 = K 0 + K 0 := by simpa only [one_smul, add_zero] using h 0 0 1
    have hz : K 0 = 0 := add_left_cancel (h0.symm.trans (add_zero _).symm)
    simpa only [zero_add, hz, RingHom.id_apply] using h 0 w r

private theorem read_clifford_sum {T A B : Type*} [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    (K : T →ₗ[ℝ] A →L[ℂ] B)
    (rA : A →ₗ[ℂ] Coordinates) (rB : B →ₗ[ℂ] Coordinates)
    (cols : Column → A) (axis : Fin 4 → T) (a : Fin 4 → ℝ)
    (coeff : Fin 4 → Op) (v : A)
    (hFrame : (∑ j : Column, (rA v) j • cols j) = v)
    (hCoeff : ∀ i z, coeff i z = ∑ j : Column, z j • rB (K (axis i) (cols j))) :
    rB (K (∑ i : Fin 4, a i • axis i) v) = ∑ i : Fin 4, a i • coeff i (rA v) := by
  have hTerm (i : Fin 4) : rB (K (axis i) v) = coeff i (rA v) := by
    calc
      rB (K (axis i) v) = rB (K (axis i) (∑ j : Column, (rA v) j • cols j)) := by
        rw [hFrame]
      _ = ∑ j : Column, (rA v) j • rB (K (axis i) (cols j)) := by
        simp only [map_sum, map_smul]
      _ = coeff i (rA v) := (hCoeff i _).symm
  have he : K (∑ i : Fin 4, a i • axis i) v =
      ∑ i : Fin 4, a i • K (axis i) v := by
    simp only [map_sum, map_smul, _root_.sum_apply, smul_apply]
  rw [he]
  change (rB.restrictScalars ℝ) (∑ i : Fin 4, a i • K (axis i) v) = _
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun z : Coordinates => a i • z) (hTerm i)

private theorem directional_read {T A : Type*} [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    (read : A →ₗ[ℂ] Coordinates) (D : T →ₗ[ℝ] A) (Y : Fin 4 → T) (w : T)
    (u : E4) (hV : (∑ i : Fin 4, u i • Y i) = w) :
    (∑ i : Fin 4, u i • read (D (Y i))) = read (D w) := by
  rw [← hV, map_sum]
  change _ = (read.restrictScalars ℝ) (∑ i : Fin 4, D (u i • Y i))
  simp only [map_sum, map_smul]
  rfl

private theorem heat_cross_sign (ψ radial cross : Pair₄) (j : ℝ)
    (h : cross = -radial - (2 + j) • ψ) :
    -((2 : ℝ) • ψ + cross) = radial + j • ψ := by
  rw [h, add_smul]
  abel

run_cmd recordBoundary "COMPACT_CHART_GERM_AND_FINITE_COORDINATE_LINEARITY"


private theorem covariant_radial_read {T A : Type*} [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    (ψ : E4 → Coordinates) (y k : E4) (γ : Fin 4 → Column → Coordinates)
    (read : A →ₗ[ℂ] Coordinates) (D : T →ₗ[ℝ] A) (Y : Fin 4 → T) (w : T)
    (hV : (∑ i : Fin 4, k i • Y i) = w)
    (hJet : ∀ i : Fin 4, read (D (Y i)) = fderiv ℝ ψ y (basis₄ i) +
      ∑ j : Column, (ψ y) j • γ i j) :
    fderiv ℝ ψ y k + (∑ i : Fin 4, k i • (∑ j : Column, (ψ y) j • γ i j)) =
      read (D w) := by
  have hb : (∑ i : Fin 4, k i • fderiv ℝ ψ y (basis₄ i)) = fderiv ℝ ψ y k := by
    simp_rw [← map_smul]
    rw [← map_sum, basis_expansion]
  have h := directional_read read D Y w k hV
  simpa only [hJet, smul_add, Finset.sum_add_distrib, hb] using h

private theorem read_cross_result {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (read : A →ₗ[ℂ] Coordinates) (outer inner gradient original : A) (δ : ℝ)
    (h : inner + outer = (-2 : ℝ) • gradient - δ • original) :
    read outer + read inner = -(read ((2 : ℝ) • gradient)) - δ • read original := by
  let r := read.restrictScalars ℝ
  change r outer + r inner = -(r ((2 : ℝ) • gradient)) - δ • r original
  rw [add_comm, ← map_add, h, map_sub, map_smul, map_smul, map_smul, neg_smul]

private def radialTransportClaim : Prop :=
    let S4 := S4StereographicMetric.S4
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
      (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
    (∀ (f : S4 → ℂ) (s : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun x => f x • s x) q v =
          f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q) →
    (∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
          inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
    ∀ (a b : S4) (c : Bool),
    let Uplus := S4LocalTwistedCharts.plusBase E a b
    let Uminus := S4LocalTwistedCharts.minusBase E a b
    let p := sphereMap c
    let O := p ⁻¹' (Uplus ∩ Uminus)
    let B := Fin 2 × Fin 2
    let C := EuclideanSpace ℂ B
    let CM := C →L[ℂ] C
    let Pair := WithLp 2 (C × C)
    let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (S4StereographicMetric.basis i)
    let gInv := fun x : E4 => (conformalFactor x ^ 2)⁻¹
    let cp := fun (j : B) (q : S4) =>
      ((S4LocalTwistedCharts.plusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q)
    let cm := fun (j : B) (q : S4) =>
      ((S4LocalTwistedCharts.minusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q)
    let coordP := fun (q : S4) (z : TwistedPlus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cp j q) z) : C)
    let coordM := fun (q : S4) (z : TwistedMinus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cm j q) z) : C)
    let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A
    let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A
    let γP := fun (i : Fin 4) (j : B) (x : E4) =>
      coordP (p x) (DP (cp j) (p x) (Y i x))
    let γM := fun (i : Fin 4) (j : B) (x : E4) =>
      coordM (p x) (DM (cm j) (p x) (Y i x))
    ∀ (Ac : Bool → Fin 4 → E4 → CM) (Bc : Bool → E4 → CM),
      (∀ (i : Fin 4) (x : E4) (v : C),
        Ac false i x v = (∑ j : B, v j • coordM (p x)
          (twistedCliffordPlus E (p x) (gInv x • Y i x) (cp j (p x)))) ∧
        Ac true i x v = (∑ j : B, v j • coordP (p x)
          (twistedCliffordMinus E (p x) (gInv x • Y i x) (cm j (p x))))) →
      (∀ (x : E4) (v : C),
        Bc false x v = (∑ i : Fin 4, Ac false i x (∑ j : B, v j • γP i j x)) ∧
        Bc true x v = (∑ i : Fin 4, Ac true i x (∑ j : B, v j • γM i j x))) →
      let act := fun (s : Bool) (f : E4 → C) (x : E4) =>
        (∑ i : Fin 4, Ac s i x (fderiv ℝ f x (S4StereographicMetric.basis i))) + Bc s x (f x)
      let Dloc := fun (f : E4 → Pair) (x : E4) =>
        (WithLp.toLp 2
          (act true (fun y => (WithLp.ofLp (f y)).2) x,
           act false (fun y => (WithLp.ofLp (f y)).1) x) : Pair)
      ∀ (p₀ : S4) (e₀ : E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p₀ : E5))ᗮ) (ρ : ℝ), 0 < ρ → ρ < Real.pi / 2 →
      let Bnormal := Metric.ball (0 : E4) ρ
      let d := fun q : S4 => InnerProductGeometry.angle (p₀ : E5) (q : E5)
      let Cap := {q : S4 | d q < ρ}
      let V := p ⁻¹' Cap
      Cap ⊆ Set.range p → V ⊆ O →
      let φ := fun x : E4 => (d (p x)) ^ 2 / 4
      let W := fun q : S4 =>
        -((2 * Real.sinc (d q))⁻¹) • S4NativeProjectedConnection.tangentProjection q (p₀ : E5)
      let J := fun v : E4 => Real.sinc ‖v‖ ^ 3
      let M := fun (x : E4) (v : Pair) =>
        let w := WithLp.ofLp v
        (WithLp.toLp 2
          (∑ i : Fin 4, fderiv ℝ φ x (S4StereographicMetric.basis i) • Ac true i x w.2,
           ∑ i : Fin 4, fderiv ℝ φ x (S4StereographicMetric.basis i) • Ac false i x w.1) : Pair)
      ∃ N : E4 → S4,
        (∀ x : E4, (N x : E5) =
          Real.cos ‖x‖ • (p₀ : E5) +
            Real.sinc ‖x‖ • ((e₀ x : (ℝ ∙ (p₀ : E5))ᗮ) : E5)) ∧
        let read := fun q : S4 => if c then RoundS4CyclicGeometry.chartInfinityOPH q
          else RoundS4CyclicGeometry.chartZeroOPH q
        let F := fun x : E4 => read (N x)
        IsOpen V ∧ ContDiffOn ℝ ∞ F Bnormal ∧ F '' Bnormal = V ∧
        (∀ x ∈ Bnormal, p (F x) = N x) ∧
        (∀ x ∈ Bnormal,
          ∑ i : Fin 4, (fderiv ℝ F x x) i • Y i (F x) = (2 : ℝ) • W (N x)) ∧
        ∀ (ψ : E4 → Pair), ContDiffOn ℝ ∞ ψ V → ∀ x ∈ Bnormal,
          let y := F x
          let q := WithLp.ofLp (ψ y)
          let radial := fderiv ℝ (ψ ∘ F) x x +
            (WithLp.toLp 2
              (∑ i : Fin 4, (fderiv ℝ F x x) i • (∑ j : B, q.1 j • γP i j y),
               ∑ i : Fin 4, (fderiv ℝ F x x) i • (∑ j : B, q.2 j • γM i j y)) : Pair)
          let cross := M y (Dloc ψ y) + Dloc (fun z => M z (ψ z)) y;
          -((2 : ℝ) • ψ y + cross) =
            radial + ((2 * J x)⁻¹ * fderiv ℝ J x x) • ψ y


set_option maxHeartbeats 3800000 in
set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
theorem native_gaussian_clifford_cross_term_is_the_exact_physical_radial_transport :
    radialTransportClaim.{u} := by
  unfold radialTransportClaim
  intro S4 E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  intro hA hComplex hMetric a b c Uplus Uminus p O B C CM Pair Y gInv
    cp cm coordP coordM DP DM γP γM Ac Bc hAc hBc act Dloc p₀ e₀ ρ hρ hHalf
    Bnormal d Cap V hCover hVO φ W J M
  obtain ⟨N, hN, hOpen, hF, hFImage, hForward, hCap, hW, hHessian, hφ, hGradient, hVelocity, hDiv⟩ :=
    phase_geometry p₀ e₀ ρ hρ hHalf c hCover
  let F := fun x : E4 => physicalChart c (N x)
  refine ⟨N, hN, hOpen, hF, hFImage, hForward, hVelocity, ?_⟩
  intro ψ hψ x hx y q radial cross
  change F '' Bnormal = V at hFImage
  have hy : y ∈ V := by
    change F x ∈ V
    rw [← hFImage]
    exact mem_image_of_mem F hx
  have hyO : y ∈ O := hVO hy
  have hNy : p y = N x := hForward x hx
  let k := fderiv ℝ F x x
  let δ := S4RoundWeightedDivergence.roundDivergence W (p y)
  have hWval : (W (N x) : E4) = (W (p y) : E4) :=
    congrArg (fun q : Sphere => (W q : E4)) hNy.symm
  have hk : (∑ i : Fin 4, k i • Y i y) = (2 : ℝ) • W (p y) :=
    (hVelocity x hx).trans (congrArg (fun v : E4 => (2 : ℝ) • v) hWval)
  have hδ : δ = 2 + (2 * J x)⁻¹ * fderiv ℝ J x x := by
    change S4RoundWeightedDivergence.roundDivergence W (p y) = _
    rw [hNy]
    exact hDiv x hx
  have hDirac := S4TwistedStereographicDiracOperator.exists_actual_smooth_chiral_stereographic_dirac_operators
    E A hA hComplex hMetric a b c
  rcases hDirac with ⟨Pp, Pm, Bp, Bm, hColP, hColM, hLowerP, hLowerM, _, _, _, hRawP, hRawM⟩
  have hAP (i : Fin 4) (z : E4) : Ac false i z = Pp i z :=
    ContinuousLinearMap.ext fun v => ((hAc i z v).1).trans (hColP i z v).symm
  have hAM (i : Fin 4) (z : E4) : Ac true i z = Pm i z :=
    ContinuousLinearMap.ext fun v => ((hAc i z v).2).trans (hColM i z v).symm
  have hBP (z : E4) : Bc false z = Bp z := by
    apply ContinuousLinearMap.ext
    intro v
    rw [(hBc z v).1, hLowerP]
    simp only [hAP, γP, coordP, p, DP, cp, Y]
    rfl
  have hBM (z : E4) : Bc true z = Bm z := by
    apply ContinuousLinearMap.ext
    intro v
    rw [(hBc z v).2, hLowerM]
    simp only [hAM, γM, coordM, p, DM, cm, Y]
    rfl
  have hActGerm (σ : Bool) (f g : E4 → C) (h : f =ᶠ[𝓝 y] g) :
      act σ f y = act σ g y := by
    simp only [act, h.fderiv_eq, h.self_of_nhds]
  let diracP := S4TwistedDirac.diracPlus E A
  let diracM := S4TwistedDirac.diracMinus E A
  have hNativeActP (s : (z : Sphere) → TwistedPlus E z)
      (hs : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun z : Sphere => Bundle.TotalSpace.mk' TensorModel (E := TwistedPlus E) z (s z))) :
      coordM (p y) (diracP s (p y)) = act false (fun z => coordP (p z) (s (p z))) y := by
    simpa only [act, hAP, hBP] using (hRawP s hs.contMDiffOn).2 y hyO
  have hNativeActM (s : (z : Sphere) → TwistedMinus E z)
      (hs : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun z : Sphere => Bundle.TotalSpace.mk' TensorModel (E := TwistedMinus E) z (s z))) :
      coordP (p y) (diracM s (p y)) = act true (fun z => coordM (p z) (s (p z))) y := by
    simpa only [act, hAM, hBM] using (hRawM s hs.contMDiffOn).2 y hyO
  run_tac do liftM (recordBoundary "ORIGINAL_B305_PRINCIPAL_AND_CONNECTION_VALUES_ARE_UNIQUE")
  let cliffPlus (s : (z : Sphere) → TwistedPlus E z) (z : Sphere) :=
    twistedCliffordPlus E z (W z) (s z)
  let cliffMinus (s : (z : Sphere) → TwistedMinus E z) (z : Sphere) :=
    twistedCliffordMinus E z (W z) (s z)
  have hCliffP (z : E4) (hz : z ∈ V) (v : TwistedPlus E (p z)) :
      coordM (p z) (twistedCliffordPlus E (p z) (W (p z)) v) =
        ∑ i : Fin 4, fderiv ℝ φ z (basis₄ i) • Ac false i z (coordP (p z) v) := by
    let K := realLinearFromAffine (twistedCliffordPlus E (p z))
      (twisted_clifford_real_tangent_linearity.1 E (p z))
    have hRepr := ((S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b).2
      (p z) (hVO hz).1).2 v
    have h := read_clifford_sum K (coordinateMap (fun j => cp j (p z)))
      (coordinateMap (fun j => cm j (p z))) (fun j => cp j (p z))
      (fun i => gInv z • Y i z) (fun i => fderiv ℝ φ z (basis₄ i))
      (fun i => Ac false i z) v hRepr.1 (fun i w => (hAc i z w).1)
    rw [hGradient z hz] at h
    exact h
  have hCliffM (z : E4) (hz : z ∈ V) (v : TwistedMinus E (p z)) :
      coordP (p z) (twistedCliffordMinus E (p z) (W (p z)) v) =
        ∑ i : Fin 4, fderiv ℝ φ z (basis₄ i) • Ac true i z (coordM (p z) v) := by
    let K := realLinearFromAffine (twistedCliffordMinus E (p z))
      (twisted_clifford_real_tangent_linearity.2 E (p z))
    have hRepr := ((S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b).2
      (p z) (hVO hz).2).2 v
    have h := read_clifford_sum K (coordinateMap (fun j => cm j (p z)))
      (coordinateMap (fun j => cp j (p z))) (fun j => cm j (p z))
      (fun i => gInv z • Y i z) (fun i => fderiv ℝ φ z (basis₄ i))
      (fun i => Ac true i z) v hRepr.1 (fun i w => (hAc i z w).2)
    rw [hGradient z hz] at h
    exact h
  let ψP : E4 → C := componentPlus ∘ ψ
  let ψM : E4 → C := componentMinus ∘ ψ
  have hψP := componentPlus.contDiff.comp_contDiffOn hψ
  have hψM := componentMinus.contDiff.comp_contDiffOn hψ
  obtain ⟨gP, hgP, hcP, hSuppP, hGermP⟩ := compact_extension_germ V hOpen y hy ψP hψP
  obtain ⟨gM, hgM, hcM, hSuppM, hGermM⟩ := compact_extension_germ V hOpen y hy ψM hψM
  obtain ⟨sP, hsP, _, hReadP, hJetP, hZeroP⟩ :=
    S4NativeCompactStereographicJetExtension.twistedPlus_global_compact_stereographic_jet_extension
      E A hA hComplex hMetric a b c gP hgP hcP
      (fun _ hz => (hVO (hSuppP hz)).1)
  obtain ⟨sM, hsM, _, hReadM, hJetM, hZeroM⟩ :=
    S4NativeCompactStereographicJetExtension.twistedMinus_global_compact_stereographic_jet_extension
      E A hA hComplex hMetric a b c gM hgM hcM
      (fun _ hz => (hVO (hSuppM hz)).2)
  run_tac do liftM (recordBoundary "ACTUAL_B274_COMPACT_JETS_FOR_BOTH_ORIGINAL_CHIRAL_FIELDS")
  let tP := cliffMinus sM
  let tM := cliffPlus sP
  let tPTotal := fun z : Sphere => Bundle.TotalSpace.mk' TensorModel (E := TwistedPlus E) z (tP z)
  let tMTotal := fun z : Sphere => Bundle.TotalSpace.mk' TensorModel (E := TwistedMinus E) z (tM z)
  have hHomM := (S4TwistedCliffordSmooth.twisted_clifford_hom_smooth.2 E).comp_contMDiffOn hW
  have hHomP := (S4TwistedCliffordSmooth.twisted_clifford_hom_smooth.1 E).comp_contMDiffOn hW
  have htPLocal : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞ tPTotal Cap := by
    simpa only [tPTotal, tP, cliffMinus, ContinuousLinearMap.coe_restrictScalars'] using
      hHomM.clm_bundle_apply hsM.contMDiffOn
  have htMLocal : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞ tMTotal Cap := by
    simpa only [tMTotal, tM, cliffPlus, ContinuousLinearMap.coe_restrictScalars'] using
      hHomP.clm_bundle_apply hsP.contMDiffOn
  have htP : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞ tPTotal := by
    intro z
    by_cases hz : z ∈ Cap
    · exact htPLocal.contMDiffAt (hCap.mem_nhds hz)
    · have hClosed : IsClosed (p '' tsupport gM) :=
        (hcM.image (sphereMap_smooth c ∞).continuous).isClosed
      have hNot : z ∉ p '' tsupport gM := by
        rintro ⟨v, hv, rfl⟩
        exact hz (hSuppM hv)
      have hGerm : tPTotal =ᶠ[𝓝 z] fun w : Sphere =>
          Bundle.TotalSpace.mk' TensorModel (E := TwistedPlus E) w (0 : TwistedPlus E w) := by
        filter_upwards [hClosed.isOpen_compl.mem_nhds hNot] with w hw
        change Bundle.TotalSpace.mk' TensorModel w (twistedCliffordMinus E w (W w) (sM w)) = _
        rw [(hZeroM w hw).1, map_zero]
      exact (Bundle.contMDiff_zeroSection ℝ (TwistedPlus E)).contMDiffAt.congr_of_eventuallyEq hGerm
  have htM : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞ tMTotal := by
    intro z
    by_cases hz : z ∈ Cap
    · exact htMLocal.contMDiffAt (hCap.mem_nhds hz)
    · have hClosed : IsClosed (p '' tsupport gP) :=
        (hcP.image (sphereMap_smooth c ∞).continuous).isClosed
      have hNot : z ∉ p '' tsupport gP := by
        rintro ⟨v, hv, rfl⟩
        exact hz (hSuppP hv)
      have hGerm : tMTotal =ᶠ[𝓝 z] fun w : Sphere =>
          Bundle.TotalSpace.mk' TensorModel (E := TwistedMinus E) w (0 : TwistedMinus E w) := by
        filter_upwards [hClosed.isOpen_compl.mem_nhds hNot] with w hw
        change Bundle.TotalSpace.mk' TensorModel w (twistedCliffordPlus E w (W w) (sP w)) = _
        rw [(hZeroP w hw).1, map_zero]
      exact (Bundle.contMDiff_zeroSection ℝ (TwistedMinus E)).contMDiffAt.congr_of_eventuallyEq hGerm
  run_tac do liftM (recordBoundary "ACTUAL_CLIFFORD_COMPACT_SECTIONS_ARE_SMOOTH_IN_SAME_CHART")

  have hReadGermP : (fun z => coordP (p z) (sP (p z))) =ᶠ[𝓝 y] ψP := by
    filter_upwards [hGermP] with z hz
    exact (hReadP z).trans hz
  have hReadGermM : (fun z => coordM (p z) (sM (p z))) =ᶠ[𝓝 y] ψM := by
    filter_upwards [hGermM] with z hz
    exact (hReadM z).trans hz
  have hCliffGermP : (fun z => coordP (p z) (tP (p z))) =ᶠ[𝓝 y]
      (fun z => componentPlus (M z (ψ z))) := by
    filter_upwards [hOpen.mem_nhds hy, hReadGermM] with z hz hr
    change coordP (p z) (twistedCliffordMinus E (p z) (W (p z)) (sM (p z))) = _
    rw [hCliffM z hz, hr]
    all_goals rfl
  have hCliffGermM : (fun z => coordM (p z) (tM (p z))) =ᶠ[𝓝 y]
      (fun z => componentMinus (M z (ψ z))) := by
    filter_upwards [hOpen.mem_nhds hy, hReadGermP] with z hz hr
    change coordM (p z) (twistedCliffordPlus E (p z) (W (p z)) (sP (p z))) = _
    rw [hCliffP z hz, hr]
    all_goals rfl
  have hBaseP : coordM (p y) (diracP sP (p y)) = act false ψP y :=
    (hNativeActP sP hsP).trans (hActGerm false _ _ hReadGermP)
  have hBaseM : coordP (p y) (diracM sM (p y)) = act true ψM y :=
    (hNativeActM sM hsM).trans (hActGerm true _ _ hReadGermM)
  have hFirstP : componentPlus (M y (Dloc ψ y)) =
      coordP (p y) (cliffMinus (diracP sP) (p y)) := by
    change _ = coordP (p y) (twistedCliffordMinus E (p y) (W (p y)) (diracP sP (p y)))
    rw [hCliffM y hy, hBaseP]
    all_goals rfl
  have hFirstM : componentMinus (M y (Dloc ψ y)) =
      coordM (p y) (cliffPlus (diracM sM) (p y)) := by
    change _ = coordM (p y) (twistedCliffordPlus E (p y) (W (p y)) (diracM sM (p y)))
    rw [hCliffP y hy, hBaseM]
    all_goals rfl
  have hSecondP : componentPlus (Dloc (fun z => M z (ψ z)) y) =
      coordP (p y) (diracM tM (p y)) :=
    ((hNativeActM tM htM).trans (hActGerm true _ _ hCliffGermM)).symm
  have hSecondM : componentMinus (Dloc (fun z => M z (ψ z)) y) =
      coordM (p y) (diracP tP (p y)) :=
    ((hNativeActP tP htP).trans (hActGerm false _ _ hCliffGermP)).symm
  run_tac do liftM (recordBoundary "BOTH_TERMS_ARE_THE_SAME_NATIVE_DIRAC_CLIFFORD_ACTIONS")
  have hψDiff := (hψ.contDiffAt (hOpen.mem_nhds hy)).differentiableAt (by simp)
  have hFDiff := (hF.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hChain : fderiv ℝ (ψ ∘ F) x x = fderiv ℝ ψ y k :=
    congrArg (fun D : E4 →L[ℝ] Pair => D x) (hψDiff.hasFDerivAt.comp x hFDiff.hasFDerivAt).fderiv
  have hChainP : componentPlus (fderiv ℝ (ψ ∘ F) x x) = fderiv ℝ ψP y k := by
    rw [hChain]
    exact congrArg (fun D : E4 →L[ℝ] C => D k)
      (componentPlus.hasFDerivAt.comp y hψDiff.hasFDerivAt).fderiv.symm
  have hChainM : componentMinus (fderiv ℝ (ψ ∘ F) x x) = fderiv ℝ ψM y k := by
    rw [hChain]
    exact congrArg (fun D : E4 →L[ℝ] C => D k)
      (componentMinus.hasFDerivAt.comp y hψDiff.hasFDerivAt).fderiv.symm
  have hJetPlus (i : Fin 4) :
      coordP (p y) (DP sP (p y) (Y i y)) =
        fderiv ℝ ψP y (basis₄ i) + ∑ j : B, (ψP y) j • γP i j y := by
    have hJet : coordP (p y) (DP sP (p y) (Y i y)) =
        fderiv ℝ gP y (basis₄ i) + ∑ j : B, (gP y) j • γP i j y := by
      simpa only [coordP, p, DP, Y, basis₄, γP, cp] using hJetP i y
    rw [hJet, hGermP.fderiv_eq, hGermP.self_of_nhds]
  have hJetMinus (i : Fin 4) :
      coordM (p y) (DM sM (p y) (Y i y)) =
        fderiv ℝ ψM y (basis₄ i) + ∑ j : B, (ψM y) j • γM i j y := by
    have hJet : coordM (p y) (DM sM (p y) (Y i y)) =
        fderiv ℝ gM y (basis₄ i) + ∑ j : B, (gM y) j • γM i j y := by
      simpa only [coordM, p, DM, Y, basis₄, γM, cm] using hJetM i y
    rw [hJet, hGermM.fderiv_eq, hGermM.self_of_nhds]
  let readP := coordinateMap (fun j => cp j (p y))
  let readM := coordinateMap (fun j => cm j (p y))
  have hRadialP : componentPlus radial = readP ((2 : ℝ) • DP sP (p y) (W (p y))) := by
    change componentPlus (fderiv ℝ (ψ ∘ F) x x +
      (WithLp.toLp 2
        ((∑ i : Fin 4, k i • (∑ j : B, q.1 j • γP i j y)),
         (∑ i : Fin 4, k i • (∑ j : B, q.2 j • γM i j y))) : Pair)) = _
    rw [map_add, hChainP]
    have h := covariant_radial_read ψP y k (fun i j => γP i j y)
      readP (DP sP (p y)).toLinearMap (fun i => Y i y) ((2 : ℝ) • W (p y)) hk hJetPlus
    rw [show (DP sP (p y)).toLinearMap ((2 : ℝ) • W (p y)) =
      (2 : ℝ) • DP sP (p y) (W (p y)) from map_smul _ _ _] at h
    exact h
  have hRadialM : componentMinus radial = readM ((2 : ℝ) • DM sM (p y) (W (p y))) := by
    change componentMinus (fderiv ℝ (ψ ∘ F) x x +
      (WithLp.toLp 2
        ((∑ i : Fin 4, k i • (∑ j : B, q.1 j • γP i j y)),
         (∑ i : Fin 4, k i • (∑ j : B, q.2 j • γM i j y))) : Pair)) = _
    rw [map_add, hChainM]
    have h := covariant_radial_read ψM y k (fun i j => γM i j y)
      readM (DM sM (p y)).toLinearMap (fun i => Y i y) ((2 : ℝ) • W (p y)) hk hJetMinus
    rw [show (DM sM (p y)).toLinearMap ((2 : ℝ) • W (p y)) =
      (2 : ℝ) • DM sM (p y) (W (p y)) from map_smul _ _ _] at h
    exact h
  have hAnti := S4NativeDiracRadialCliffordAnticommutator.original_dirac_clifford_gradient_anticommutator_is_covariant_transport_and_divergence
    E A hComplex Cap hCap W hW (p y) hy (hHessian (p y) hy)
  have hRead0P : componentPlus (ψ y) = readP (sP (p y)) := hReadGermP.self_of_nhds.symm
  have hRead0M : componentMinus (ψ y) = readM (sM (p y)) := hReadGermM.self_of_nhds.symm
  have hCross : cross = -radial - δ • ψ y := by
    apply pair_extensional
    · change componentPlus (M y (Dloc ψ y) + Dloc (fun z => M z (ψ z)) y) =
        componentPlus (-radial - δ • ψ y)
      rw [map_add, map_sub, map_neg, map_smul, hFirstP, hSecondP, hRadialP,
        hRead0P]
      exact read_cross_result readP (cliffMinus (diracP sP) (p y)) (diracM tM (p y))
        (DP sP (p y) (W (p y))) (sP (p y)) δ
        (hAnti.1 sP (hsP.mdifferentiableAt (by simp)))
    · change componentMinus (M y (Dloc ψ y) + Dloc (fun z => M z (ψ z)) y) =
        componentMinus (-radial - δ • ψ y)
      rw [map_add, map_sub, map_neg, map_smul, hFirstM, hSecondM, hRadialM,
        hRead0M]
      exact read_cross_result readM (cliffPlus (diracM sM) (p y)) (diracP tP (p y))
        (DM sM (p y) (W (p y))) (sM (p y)) δ
        (hAnti.2 sM (hsM.mdifferentiableAt (by simp)))
  rw [hδ] at hCross
  exact heat_cross_sign (ψ y) radial cross _ hCross

run_cmd recordBoundary "ORIGINAL_CROSS_EQUALS_SIGNED_RADIAL_AND_ROUND_DIVERGENCE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativePhysicalGaussianRadialTransport
