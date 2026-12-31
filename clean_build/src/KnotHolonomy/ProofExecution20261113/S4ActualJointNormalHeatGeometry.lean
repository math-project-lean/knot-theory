import KnotHolonomy.ProofExecution20261113.S4JointNormalTwistedConnectionCoefficients
import KnotHolonomy.ProofExecution20261113.S4JointPhysicalNormalInverse
import KnotHolonomy.ProofExecution20261113.S4NativeHeatPhaseGradientAndDivergence
import KnotHolonomy.ProofExecution20261113.S4NativeNormalExponentialAndRadialJacobian
import KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates
open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped Pointwise ENNReal BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4ActualJointNormalHeatGeometry

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B656:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if (cwd.parent.bind (fun p => p.fileName)) == some "jobs" then
    IO.FS.withFile ".lake/build/log_76d3017e908b_B656_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B656" then
    IO.FS.withFile "B656_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "BEGIN"

private abbrev NormalAt (p : S4StereographicMetric.S4) := (ℝ ∙ (p : E5))ᗮ
private abbrev Joint := E4 × E4

private theorem ambient_metric (c : Bool) (y u v : E4) :
    inner ℝ (ambientDerivative c y u) (ambientDerivative c y v) =
      conformalFactor y ^ 2 * inner ℝ u v := by
  have h := (native_metric c y u v).2.2
  unfold roundInner at h
  rw [(native_metric c y u v).1, (native_metric c y v u).1] at h
  exact h

private theorem normalized_ambient_norm (c : Bool) (y v : E4) :
    ‖(conformalFactor y)⁻¹ • ambientDerivative c y v‖ = ‖v‖ := by
  have hpos : 0 < conformalFactor y := conformalFactor_positive y
  have hm : ‖ambientDerivative c y v‖ ^ 2 = conformalFactor y ^ 2 * ‖v‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using ambient_metric c y v v
  have hn : ‖ambientDerivative c y v‖ = conformalFactor y * ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hpos.le (norm_nonneg _))).mp
    rw [mul_pow]
    exact hm
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le), hn, ← mul_assoc,
    inv_mul_cancel₀ hpos.ne', one_mul]

private def normalRead (c : Bool) (y : E4) : E4 →ₗᵢ[ℝ] NormalAt (sphereMap c y) where
  toLinearMap := (((conformalFactor y)⁻¹ • ambientDerivative c y).toLinearMap).codRestrict
    (NormalAt (sphereMap c y)) (fun v => by
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      change inner ℝ (sigma c y) ((conformalFactor y)⁻¹ • ambientDerivative c y v) = 0
      rw [real_inner_smul_right, (native_metric c y v v).2.1, mul_zero])
  norm_map' := normalized_ambient_norm c y

private def normalFrame (c : Bool) (y : E4)
    (hDim : Module.finrank ℝ (NormalAt (sphereMap c y)) = 4) :
    E4 ≃ₗᵢ[ℝ] NormalAt (sphereMap c y) where
  toLinearEquiv := LinearEquiv.ofInjectiveOfFinrankEq (normalRead c y).toLinearMap
    (normalRead c y).injective
    ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).trans hDim.symm)
  norm_map' := (normalRead c y).norm_map

private theorem normalFrame_value (c : Bool) (y : E4)
    (hDim : Module.finrank ℝ (NormalAt (sphereMap c y)) = 4) (v : E4) :
    ((normalFrame c y hDim v : NormalAt (sphereMap c y)) : E5) =
      (conformalFactor y)⁻¹ • ambientDerivative c y v := rfl

private def physicalChart (c : Bool) (q : S4StereographicMetric.S4) : E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH q else RoundS4CyclicGeometry.chartZeroOPH q

private theorem physicalChart_left (c : Bool) : Function.LeftInverse (physicalChart c) (sphereMap c) := by
  have hCharts := S4StereographicTransitionPositive.actual_chart_transition
  cases c
  · rw [← hCharts.1]
    exact RoundS4CyclicGeometry.chartZero_inverse
  · rw [← hCharts.2.1]
    exact RoundS4CyclicGeometry.chartInfinity_inverse

private theorem fixed_center_derivative (F : Joint → E4) {Ω : Set Joint}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω) (z : Joint) (hz : z ∈ Ω) (v : E4) :
    fderiv ℝ (fun x : E4 => F (x,z.2)) z.1 v = fderiv ℝ F z (v, (0 : E4)) := by
  have hAt := ((hF.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have hComp := hAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
  exact congrArg (fun D : E4 →L[ℝ] E4 => D v) hComp.fderiv

private theorem actual_caps (c : Bool) (r : ℝ) (hr : 0 < r) (hrHalf : r < Real.pi / 2)
    (O Y : Set E4) (N : Joint → S4StereographicMetric.S4) (F : Joint → E4)
    (hN : ∀ z : Joint, (N z : E5) =
      Real.cos ‖z.1‖ • ((sphereMap c z.2 : S4StereographicMetric.S4) : E5) +
        Real.sinc ‖z.1‖ • ((conformalFactor z.2)⁻¹ • ambientDerivative c z.2 z.1))
    (hChart : ∀ z ∈ (Metric.ball (0 : E4) r ×ˢ Y), F z ∈ O ∧ sphereMap c (F z) = N z) :
    letI : MeasurableSpace S4StereographicMetric.S4 := S4RoundVolume.borelMeasurableSpace
    letI : BorelSpace S4StereographicMetric.S4 := S4RoundVolume.borelSpace
    let Ba := Metric.ball (0 : E4) r
    let J := fun x : E4 => Real.sinc ‖x‖ ^ 3
    let d := fun (y : E4) (q : S4StereographicMetric.S4) => InnerProductGeometry.angle (sphereMap c y : E5) (q : E5)
    let W := fun (y : E4) (q : S4StereographicMetric.S4) =>
      -((2 * Real.sinc (d y q))⁻¹) •
        S4NativeProjectedConnection.tangentProjection q (sphereMap c y : E5)
    ∀ y ∈ Y,
      let Ccap := {q : S4StereographicMetric.S4 | d y q < r}
      let Fn := fun x : E4 => F (x,y)
      let Nn := fun x : E4 => N (x,y)
      (∃ e : E4 ≃ₗᵢ[ℝ] NormalAt (sphereMap c y),
        ∀ v : E4, ((e v : NormalAt (sphereMap c y)) : E5) =
          (conformalFactor y)⁻¹ • ambientDerivative c y v) ∧
      Nn '' Ba = Ccap ∧ Ccap ⊆ Set.range (sphereMap c) ∧
      sphereMap c ⁻¹' Ccap ⊆ O ∧ Fn '' Ba = sphereMap c ⁻¹' Ccap ∧
      Measure.map Nn (((volume : Measure E4).restrict Ba).withDensity
        (fun x => ENNReal.ofReal (J x))) = S4RoundVolume.roundVolume.restrict Ccap ∧
      ∀ x ∈ Ba, S4RoundWeightedDivergence.roundDivergence (W y) (N (x,y)) =
        2 + (2 * J x)⁻¹ * fderiv ℝ J x x := by
  intro Ba J d W y hy Ccap Fn Nn
  have hDim :=
    (S4NativeNormalExponentialAndRadialJacobian.round_sphere_normal_exponential_has_exact_radial_metric_and_jacobian
      (sphereMap c y)).1
  let e : E4 ≃ₗᵢ[ℝ] NormalAt (sphereMap c y) := normalFrame c y hDim
  obtain ⟨M, hM, _, hImage, _, _, hMeasure, _, _, _, _, hDiv⟩ :=
    S4NativeHeatPhaseGradientAndDivergence.actual_round_heat_phase_has_its_symmetric_radial_gradient_and_exact_divergence
      (sphereMap c y) e r hr hrHalf
  have hSame : Nn = M := by
    funext x
    apply Subtype.ext
    change (N (x,y) : E5) = (M x : E5)
    rw [hN, hM, normalFrame_value]
  subst M
  have hImageExact : Nn '' Ba = Ccap := hImage
  have hChartAt (x : E4) (hx : x ∈ Ba) : Fn x ∈ O ∧ sphereMap c (Fn x) = Nn x :=
    hChart (x,y) ⟨hx, hy⟩
  have hRange : Ccap ⊆ Set.range (sphereMap c) := by
    intro q hq
    have hq' : q ∈ Nn '' Ba := hImageExact.symm ▸ hq
    obtain ⟨x,hx,hxq⟩ := hq'
    exact ⟨Fn x, (hChartAt x hx).2.trans hxq⟩
  have hRead (t : E4) (ht : t ∈ sphereMap c ⁻¹' Ccap) :
      ∃ x ∈ Ba, Fn x = t := by
    have ht' : sphereMap c t ∈ Nn '' Ba := hImageExact.symm ▸ ht
    obtain ⟨x,hx,hxt⟩ := ht'
    exact ⟨x,hx,(physicalChart_left c).injective ((hChartAt x hx).2.trans hxt)⟩
  have hPreimage : sphereMap c ⁻¹' Ccap ⊆ O := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := hRead t ht
    exact (hChartAt x hx).1
  have hFImage : Fn '' Ba = sphereMap c ⁻¹' Ccap := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      change sphereMap c (Fn x) ∈ Ccap
      rw [(hChartAt x hx).2, ← hImageExact]
      exact ⟨x,hx,rfl⟩
    · exact fun t ht => hRead t ht
  exact ⟨⟨e, normalFrame_value c y hDim⟩, hImageExact, hRange, hPreimage, hFImage, hMeasure,
    fun x hx => (hDiv x hx).2⟩

run_cmd recordBoundary "ACTUAL_CENTER_ISOMETRY_CAPS_MEASURE_AND_SLICE"

private abbrev Column := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Column
private abbrev Chiral := Coordinates →L[ℂ] Coordinates
private abbrev ChiralPair := WithLp 2 (Coordinates × Coordinates)
private abbrev RankEight := EuclideanSpace ℂ (Fin 8)
private abbrev RankOp := RankEight →L[ℂ] RankEight

private theorem basis_repr (v : E4) :
    (∑ k : Fin 4, v k • S4StereographicMetric.basis k) = v := by
  simpa only [S4StereographicMetric.basis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private theorem linear_basis_expansion {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (D : E4 →ₗ[ℝ] V) (v : E4) :
    D v = ∑ k : Fin 4, v k • D (S4StereographicMetric.basis k) := by
  calc
    D v = D (∑ k : Fin 4, v k • S4StereographicMetric.basis k) :=
      congrArg D (basis_repr v).symm
    _ = _ := by simp only [map_sum, map_smul]

private theorem connection_direction_expansion (T : Column → E4 →ₗ[ℝ] Coordinates)
    (u : Coordinates) (v : E4) :
    (∑ j : Column, u j • T j v) =
      ∑ k : Fin 4, v k • (∑ j : Column, u j • T j (S4StereographicMetric.basis k)) := by
  let C : E4 →ₗ[ℝ] Coordinates := ∑ j : Column, u j • T j
  have hC (x : E4) : C x = ∑ j : Column, u j • T j x := by
    simp only [C, LinearMap.sum_apply, LinearMap.smul_apply]
  simpa only [hC] using linear_basis_expansion C v

private theorem smooth_comp {V S T : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℂ S] [IsScalarTower ℝ ℂ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedSpace ℂ T] [IsScalarTower ℝ ℂ T]
    {Ω : Set Joint} {A : Joint → S →L[ℂ] T} {B : Joint → V →L[ℂ] S}
    (hA : ContDiffOn ℝ ∞ A Ω) (hB : ContDiffOn ℝ ∞ B Ω) :
    ContDiffOn ℝ ∞ (fun z => (A z).comp (B z)) Ω :=
  ((ContinuousLinearMap.compL ℂ V S T).bilinearRestrictScalars ℝ).isBoundedBilinearMap.contDiff
    |>.comp_contDiffOn (hA.prodMk hB)

private abbrev coordProd := WithLp.prodContinuousLinearEquiv 2 ℂ Coordinates Coordinates

private def rankOp (Xi : ChiralPair ≃ₗᵢ[ℂ] RankEight) (p m : Chiral) : RankOp :=
  let read := Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let write := Xi.toContinuousLinearEquiv.toContinuousLinearMap.comp coordProd.symm.toContinuousLinearMap
  let plus := (p.comp (WithLp.fstL 2 ℂ Coordinates Coordinates)).comp read
  let minus := (m.comp (WithLp.sndL 2 ℂ Coordinates Coordinates)).comp read
  write.comp ((ContinuousLinearMap.inl ℂ Coordinates Coordinates).comp plus +
    (ContinuousLinearMap.inr ℂ Coordinates Coordinates).comp minus)

private theorem rankOp_readout (Xi : ChiralPair ≃ₗᵢ[ℂ] RankEight) (p m : Chiral) (u : ChiralPair) :
    rankOp Xi p m (Xi u) = Xi (WithLp.toLp 2 (p (WithLp.ofLp u).1, m (WithLp.ofLp u).2)) := by
  change Xi (WithLp.toLp 2
    ((p (WithLp.ofLp (Xi.symm (Xi u))).1, 0) + (0, m (WithLp.ofLp (Xi.symm (Xi u))).2))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  simp only [Prod.mk_add_mk, add_zero, zero_add]

private theorem rankOp_smooth (Xi : ChiralPair ≃ₗᵢ[ℂ] RankEight)
    {Ω : Set Joint} {p m : Joint → Chiral}
    (hp : ContDiffOn ℝ ∞ p Ω) (hm : ContDiffOn ℝ ∞ m Ω) :
    ContDiffOn ℝ ∞ (fun z => rankOp Xi (p z) (m z)) Ω := by
  unfold rankOp
  exact smooth_comp contDiffOn_const
    ((smooth_comp contDiffOn_const
      (smooth_comp (smooth_comp hp contDiffOn_const) contDiffOn_const)).add
     (smooth_comp contDiffOn_const
      (smooth_comp (smooth_comp hm contDiffOn_const) contDiffOn_const)))

private theorem rankOp_skew (Xi : ChiralPair ≃ₗᵢ[ℂ] RankEight) (p m : Chiral)
    (hp : p.adjoint = -p) (hm : m.adjoint = -m) :
    (rankOp Xi p m).adjoint = -(rankOp Xi p m) := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨u, rfl⟩ := Xi.surjective x
  apply ext_inner_right ℂ
  intro y
  obtain ⟨v, rfl⟩ := Xi.surjective y
  rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left,
    rankOp_readout, rankOp_readout, Xi.inner_map_map, Xi.inner_map_map]
  simp only [WithLp.prod_inner_apply]
  rw [← p.adjoint_inner_left, hp, ← m.adjoint_inner_left, hm]
  simp only [neg_apply, inner_neg_left, neg_add]

private def coordinateWeight (w : Fin 4 → Coordinates) : E4 →ₗ[ℝ] Coordinates :=
  ∑ k : Fin 4, (EuclideanSpace.proj (𝕜 := ℝ) k).toLinearMap.smulRight (w k)

private theorem coordinateWeight_apply (w : Fin 4 → Coordinates) (v : E4) :
    coordinateWeight w v = ∑ k : Fin 4, v k • w k := by
  simp only [coordinateWeight, LinearMap.sum_apply, LinearMap.smulRight_apply]
  apply Finset.sum_congr rfl
  intro k _
  rfl

private theorem radial_readout (Xi : ChiralPair ≃ₗᵢ[ℂ] RankEight) (G : Fin 4 → RankOp)
    (D : Joint →L[ℝ] E4) (x : E4) (u : ChiralPair) (p m : Fin 4 → Coordinates)
    (h : ∀ i : Fin 4,
      G i (Xi u) = Xi (WithLp.toLp 2
        (coordinateWeight p (D (S4StereographicMetric.basis i, 0)),
         coordinateWeight m (D (S4StereographicMetric.basis i, 0))))) :
    (∑ i : Fin 4, x i • G i) (Xi u) = Xi (WithLp.toLp 2
      (coordinateWeight p (D (x,0)), coordinateWeight m (D (x,0)))) := by
  let T : E4 →ₗ[ℝ] RankEight := (Xi.toLinearMap.restrictScalars ℝ).comp
    ((WithLp.linearEquiv 2 ℝ (Coordinates × Coordinates)).symm.toLinearMap.comp
      (((coordinateWeight p).prod (coordinateWeight m)).comp
        (D.toLinearMap.comp (ContinuousLinearMap.inl ℝ E4 E4).toLinearMap)))
  have hT (v : E4) : T v = Xi (WithLp.toLp 2
      (coordinateWeight p (D (v,0)), coordinateWeight m (D (v,0)))) := rfl
  have hG (i : Fin 4) : G i (Xi u) = T (S4StereographicMetric.basis i) :=
    (h i).trans (hT _).symm
  rw [← hT, linear_basis_expansion T x]
  simp only [sum_apply, smul_apply, hG]

run_cmd recordBoundary "RANK_EIGHT_UNITARY_SKEW_AND_EULER"

private def frameRead {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (cols : Column → X) : X →ₗ[ℂ] Coordinates :=
  (WithLp.linearEquiv 2 ℂ (Column → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi fun i => (innerSL ℂ (cols i)).toLinearMap)

private theorem native_connection_expansion {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
    (c : Bool) (y : E4) (cols : Column → X)
    (K : Column → TangentSpace (𝓡 4) (sphereMap c y) →L[ℝ] X) (v : E4) (u : Coordinates) :
    (∑ j : Column, u j • frameRead cols (K j (nativeTangent c y v))) =
      ∑ k : Fin 4, v k • (∑ j : Column, u j •
        frameRead cols (K j (nativeTangent c y (S4StereographicMetric.basis k)))) := by
  let D : E4 →L[ℝ] TangentSpace (𝓡 4) (sphereMap c y) :=
    (mfderiv 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) y).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
  let T (j : Column) : E4 →ₗ[ℝ] Coordinates :=
    ((frameRead cols).restrictScalars ℝ).comp ((K j).toLinearMap.comp D.toLinearMap)
  exact connection_direction_expansion T u v

run_cmd recordBoundary "ACTUAL_LINEAR_NATIVE_FOUR_DIRECTION_EXPANSION"

set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
theorem actual_joint_heat_chart_supplies_the_same_caps_inverse_and_rank_eight_radial_connection :
  letI : MeasurableSpace S4StereographicMetric.S4 := S4RoundVolume.borelMeasurableSpace;
  letI : BorelSpace S4StereographicMetric.S4 := S4RoundVolume.borelSpace;
let S4 := S4StereographicMetric.S4;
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
∀ (a b : S4) (c : Bool),
  let Uplus := S4LocalTwistedCharts.plusBase E a b;
  let Uminus := S4LocalTwistedCharts.minusBase E a b;
  let O := sphereMap c ⁻¹' (Uplus ∩ Uminus);
  let Z := E4 × E4;
  let B := Fin 2 × Fin 2;
  let C := EuclideanSpace ℂ B;
  let L := C →L[ℂ] C;
  let Dplus := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
  let Dminus := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
  let colP := fun (j : B) (q : S4) =>
    ((S4LocalTwistedCharts.plusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q);
  let colM := fun (j : B) (q : S4) =>
    ((S4LocalTwistedCharts.minusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q);
  let coordP := fun (q : S4) (z : TwistedPlus E q) =>
    (WithLp.toLp 2 (fun j : B => inner ℂ (colP j q) z) : C);
  let coordM := fun (q : S4) (z : TwistedMinus E q) =>
    (WithLp.toLp 2 (fun j : B => inner ℂ (colM j q) z) : C);
  let unitRead := fun (y v : E4) => (conformalFactor y)⁻¹ • ambientDerivative c y v;
  let normalValue := fun (z : Z) =>
    Real.cos ‖z.1‖ • ((sphereMap c z.2 : S4) : E5) + Real.sinc ‖z.1‖ • unitRead z.2 z.1;
  let physicalRead := fun q : S4 =>
    if c then RoundS4CyclicGeometry.chartInfinityOPH q else RoundS4CyclicGeometry.chartZeroOPH q;
  let Pair := WithLp 2 (C × C)
  let F₈ := EuclideanSpace ℂ (Fin 8)
  let M₈ := F₈ →L[ℂ] F₈
  let idx : B ⊕ B ≃ Fin 8 := (Fintype.equivFin (B ⊕ B)).trans
    (Equiv.cast (congrArg Fin (by decide : Fintype.card (B ⊕ B) = 8)))
  let Xi : Pair ≃ₗᵢ[ℂ] F₈ :=
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : B ⊕ B => ℂ)).symm.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ idx)
  let Yvec := fun (i : Fin 4) (x : E4) => nativeTangent c x (S4StereographicMetric.basis i)
  let γP := fun (i : Fin 4) (j : B) (x : E4) =>
    coordP (sphereMap c x) (Dplus (colP j) (sphereMap c x) (Yvec i x))
  let γM := fun (i : Fin 4) (j : B) (x : E4) =>
    coordM (sphereMap c x) (Dminus (colM j) (sphereMap c x) (Yvec i x))
  let J := fun x : E4 => Real.sinc ‖x‖ ^ 3
  let d := fun (y : E4) (q : S4) =>
    InnerProductGeometry.angle (sphereMap c y : E5) (q : E5)
  let W := fun (y : E4) (q : S4) =>
    -((2 * Real.sinc (d y q))⁻¹) •
      S4NativeProjectedConnection.tangentProjection q (sphereMap c y : E5)
  ∀ y₀ ∈ O,
    ∃ (r R : ℝ) (N : Z → S4),
      0 < r ∧ r < Real.pi / 2 ∧ 0 < R ∧
      (∀ z : Z, (N z : E5) = normalValue z) ∧
      let Ba := Metric.ball (0 : E4) r
      let Y := Metric.ball y₀ R
      let Ω := Ba ×ˢ Y
      let F := fun z : Z => physicalRead (N z)
      let S := fun z : Z => (F z, z.2)
      let V := S '' Ω
      ContDiffOn ℝ ∞ F Ω ∧ IsOpen V ∧ Y ⊆ O ∧
      (∀ z ∈ Ω, F z ∈ O ∧ sphereMap c (F z) = N z ∧ d z.2 (N z) = ‖z.1‖) ∧
      (∀ z ∈ Ω, ∀ v : E4,
        fderiv ℝ (fun x : E4 => F (x, z.2)) z.1 v = fderiv ℝ F z (v, (0 : E4))) ∧
      (∀ y ∈ Y,
        let Ccap := {q : S4 | d y q < r}
        let Fn := fun x : E4 => F (x, y)
        let Nn := fun x : E4 => N (x, y)
        (∃ e : E4 ≃ₗᵢ[ℝ] (ℝ ∙ (sphereMap c y : E5))ᗮ,
          ∀ v : E4, ((e v : (ℝ ∙ (sphereMap c y : E5))ᗮ) : E5) = unitRead y v) ∧
        Nn '' Ba = Ccap ∧ Ccap ⊆ Set.range (sphereMap c) ∧
        sphereMap c ⁻¹' Ccap ⊆ O ∧
        Fn '' Ba = sphereMap c ⁻¹' Ccap ∧
        Measure.map Nn (((volume : Measure E4).restrict Ba).withDensity
          (fun x => ENNReal.ofReal (J x))) = S4RoundVolume.roundVolume.restrict Ccap ∧
        ∀ x ∈ Ba,
          S4RoundWeightedDivergence.roundDivergence (W y) (N (x, y)) =
            2 + (2 * J x)⁻¹ * fderiv ℝ J x x) ∧
      ∃ (Linv : Z → Z) (Γ : Fin 4 → Z → M₈),
        ContDiffOn ℝ ∞ Linv V ∧
        (∀ z ∈ Ω, Linv (S z) = z) ∧
        (∀ w ∈ V, Linv w ∈ Ω ∧ S (Linv w) = w ∧ (Linv w).2 = w.2) ∧
        (∀ y ∈ Y, N (0, y) = sphereMap c y ∧ S (0, y) = (y, y) ∧ Linv (y, y) = (0, y)) ∧
        (∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) ∧
        (∀ i z, z ∈ Ω → (Γ i z).adjoint = -(Γ i z)) ∧
        (∀ (i : Fin 4) z, z ∈ Ω → ∀ u : Pair,
          let v := WithLp.ofLp u
          let h := fderiv ℝ F z (S4StereographicMetric.basis i, (0 : E4))
          Γ i z (Xi u) = Xi (WithLp.toLp 2
            (∑ k : Fin 4, h k • (∑ j : B, v.1 j • γP k j (F z)),
             ∑ k : Fin 4, h k • (∑ j : B, v.2 j • γM k j (F z))))) ∧
        ∀ z ∈ Ω, ∀ u : Pair,
          let v := WithLp.ofLp u
          let h := fderiv ℝ F z (z.1, (0 : E4))
          (∑ i : Fin 4, z.1 i • Γ i z) (Xi u) = Xi (WithLp.toLp 2
            (∑ k : Fin 4, h k • (∑ j : B, v.1 j • γP k j (F z)),
             ∑ k : Fin 4, h k • (∑ j : B, v.2 j • γM k j (F z)))) := by
  intro S4 E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hComplex hMetric a b c Uplus Uminus O Z B C L Dplus Dminus colP colM coordP coordM
    unitRead normalValue physicalRead Pair F₈ M₈ idx Xi Yvec γP γM J d W y₀ hy₀
  obtain ⟨r, R, N, hr, hrHalf, hR, hN, hN0, _, hF, hChart, hF0, _, GP, GM, hSmooth, hSkew, hDirect⟩ :=
    S4JointNormalTwistedConnectionCoefficients.actual_joint_normal_chart_supplies_both_skew_tensor_connection_coefficients
      E A hA hComplex hMetric a b c y₀ hy₀
  refine ⟨r, R, N, hr, hrHalf, hR, hN, ?_⟩
  intro Ba Y Ω F S V
  have hY : IsOpen Y := Metric.isOpen_ball
  have hΩ : IsOpen Ω := Metric.isOpen_ball.prod hY
  have hCenter (y : E4) (hy : y ∈ Y) : (0,y) ∈ Ω :=
    ⟨Metric.mem_ball_self hr,hy⟩
  have hYO : Y ⊆ O := by
    intro y hy
    have h := (hChart (0,y) (hCenter y hy)).1
    rwa [hF0 y hy] at h
  have hValue (z : Z) (hz : z ∈ Ω) : (sphereMap c (F z) : E5) = normalValue z :=
    (congrArg (fun q : S4 => (q : E5)) (hChart z hz).2.1).trans (hN z)
  obtain ⟨hOpen, _, Linv, hLinv, hLeft, hRight, hDiag, _, _⟩ :=
    S4JointPhysicalNormalInverse.actual_joint_normal_to_stereographic_map_has_smooth_inverse
      c r hr hrHalf Y hY F hF hValue
  run_tac do liftM (recordBoundary "SAME_B649_CHART_AND_ACTUAL_B652_INVERSE")
  refine ⟨hF, hOpen, hYO, hChart, fixed_center_derivative F hΩ hF, ?_, ?_⟩
  · exact actual_caps c r hr hrHalf O Y N F hN (fun z hz => ⟨(hChart z hz).1, (hChart z hz).2.1⟩)
  run_tac do liftM (recordBoundary "SAME_FIXED_CENTER_CAP_VOLUME_AND_DIVERGENCE")
  let Γ (i : Fin 4) (z : Z) : M₈ := rankOp Xi (GP i z) (GM i z)
  have hXSmooth (i : Fin 4) : ContDiffOn ℝ ∞ (Γ i) Ω :=
    rankOp_smooth Xi (hSmooth i).1 (hSmooth i).2
  have hXSkew (i : Fin 4) (z : Z) (hz : z ∈ Ω) : (Γ i z).adjoint = -(Γ i z) :=
    rankOp_skew Xi (GP i z) (GM i z) (hSkew i z hz).1 (hSkew i z hz).2
  have hRead (i : Fin 4) (z : Z) (hz : z ∈ Ω) (u : Pair) :
      let v := WithLp.ofLp u
      let h := fderiv ℝ F z (S4StereographicMetric.basis i, (0 : E4))
      Γ i z (Xi u) = Xi (WithLp.toLp 2
        (∑ k : Fin 4, h k • (∑ j : B, v.1 j • γP k j (F z)),
         ∑ k : Fin 4, h k • (∑ j : B, v.2 j • γM k j (F z)))) := by
    intro v h
    let q := sphereMap c (F z)
    have hp : GP i z v.1 = ∑ k : Fin 4, h k • (∑ j : B, v.1 j • γP k j (F z)) :=
      (hDirect i z hz v.1).1.trans
        (native_connection_expansion c (F z) (fun j => colP j q)
          (fun j => Dplus (colP j) q) h v.1)
    have hm : GM i z v.2 = ∑ k : Fin 4, h k • (∑ j : B, v.2 j • γM k j (F z)) :=
      (hDirect i z hz v.2).2.trans
        (native_connection_expansion c (F z) (fun j => colM j q)
          (fun j => Dminus (colM j) q) h v.2)
    change rankOp Xi (GP i z) (GM i z) (Xi u) = _
    rw [rankOp_readout]
    change Xi (WithLp.toLp 2 (GP i z v.1, GM i z v.2)) = _
    rw [hp, hm]
  run_tac do liftM (recordBoundary "EXACT_TWO_NATIVE_CHIRAL_PHYSICAL_COLUMN_READOUTS")
  refine ⟨Linv, Γ, hLinv, hLeft, hRight, (fun y hy => ⟨hN0 y, hDiag y hy⟩),
    hXSmooth, hXSkew, hRead, ?_⟩
  intro z hz u v h
  let p (k : Fin 4) : C := ∑ j : B, v.1 j • γP k j (F z)
  let m (k : Fin 4) : C := ∑ j : B, v.2 j • γM k j (F z)
  have hDirections (i : Fin 4) :
      Γ i z (Xi u) = Xi (WithLp.toLp 2
        (coordinateWeight p (fderiv ℝ F z (S4StereographicMetric.basis i, 0)),
         coordinateWeight m (fderiv ℝ F z (S4StereographicMetric.basis i, 0)))) := by
    simpa only [coordinateWeight_apply] using hRead i z hz u
  change ((∑ i : Fin 4, z.1 i • Γ i z) (Xi u)) =
    Xi (WithLp.toLp 2 (∑ k : Fin 4, h k • p k, ∑ k : Fin 4, h k • m k))
  simpa only [coordinateWeight_apply] using
    radial_readout Xi (fun i => Γ i z) (fderiv ℝ F z) z.1 u p m hDirections

run_cmd recordBoundary "ACTUAL_WHOLE_JOINT_HEAT_GEOMETRY"


run_cmd recordBoundary "SOURCE_EOF"


end KnotHolonomy.ProofExecution20261113.S4ActualJointNormalHeatGeometry
