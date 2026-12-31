import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSpectralColorsSupplyTheirFourEndWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSameSpectralColorsSatisfyTheActualFlatEndAdjointLaw

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development SphereIntegration SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace GaugeGeometry ManifoldConnections KnotHolonomy.Analysis.SU2AngularConnection
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDOutgoingNativeScalarGraphHasItsActualGap
universe u v


private theorem norm_toLp_zero_snd {E : Type*} [NormedAddCommGroup E] (x : E) :
    ‖WithLp.toLp 2 (x, (0 : E))‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp

private theorem same_squared_graph_coercive
    {R H V : Type*}
    [NormedAddCommGroup R] [InnerProductSpace ℝ R]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : H →ₗ.[ℝ] H) (ι : R →ₗᵢ[ℝ] H)
    (split : V ≃ₗᵢ[ℝ] WithLp 2 (R × R))
    (hSym : ∀ {a b c d : H}, (a,b) ∈ D.graph → (c,d) ∈ D.graph →
      ⟪b,c⟫_ℝ = ⟪a,d⟫_ℝ)
    (TB : V →ₗ.[ℂ] V) (eb : HilbertBasis ℕ ℂ V)
    (freq : ℕ → ℝ) (γ : ℝ) (hγ : 0 < γ) (hgap : ∀ j, γ ≤ freq j)
    (hTB : ∀ x y : V, (x,y) ∈ TB.graph →
      (∃ z : H, (ι (split x).fst,z) ∈ D.graph ∧ (z,ι (split y).fst) ∈ D.graph) ∧
      (∃ z : H, (ι (split x).snd,z) ∈ D.graph ∧ (z,ι (split y).snd) ∈ D.graph))
    (hEig : ∀ j, (eb j, ((freq j : ℂ)^2) • eb j) ∈ TB.graph)
    (f : R) (w : H) (hw : (ι f,w) ∈ D.graph) :
    γ * ‖f‖ ≤ ‖w‖ := by
  classical
  let : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  have hsplit (x y : V) :
      ⟪(split x).fst,(split y).fst⟫_ℝ + ⟪(split x).snd,(split y).snd⟫_ℝ =
        (⟪x,y⟫_ℂ).re := by
    change ⟪split x,split y⟫_ℝ = _
    exact (split.inner_map_map x y).trans (real_inner_eq_re_inner ℂ x y)
  let x : V := split.symm (WithLp.toLp 2 (f, (0 : R)))
  have hx : split x = WithLp.toLp 2 (f, (0 : R)) := split.apply_symm_apply _
  let c (j : ℕ) : ℂ := eb.repr x j
  let ρ (j : ℕ) : ℝ := (freq j ^ 2)⁻¹
  let d (j : ℕ) : ℂ := (ρ j : ℂ) * c j
  let a (s : Finset ℕ) : V := ∑ j ∈ s, d j • eb j
  let b (s : Finset ℕ) : V := ∑ j ∈ s, c j • eb j
  have hpos (j : ℕ) : 0 < freq j := hγ.trans_le (hgap j)
  have hd (j : ℕ) : d j * (freq j : ℂ)^2 = c j := by
    have hd₀ : (ρ j : ℂ) * (freq j : ℂ)^2 = 1 := by
      dsimp only [ρ]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, inv_mul_cancel₀
        (pow_ne_zero 2 (hpos j).ne'), Complex.ofReal_one]
    calc
      d j * (freq j : ℂ)^2 = ((ρ j : ℂ) * (freq j : ℂ)^2) * c j := by dsimp [d]; ring
      _ = c j := by rw [hd₀, one_mul]
  have hTerm (j : ℕ) : (d j • eb j,c j • eb j) ∈ TB.graph := by
    simpa only [Prod.smul_mk, smul_smul, hd] using TB.graph.smul_mem (d j) (hEig j)
  have hPartial (s : Finset ℕ) : (a s,b s) ∈ TB.graph := by
    have h := TB.graph.sum_mem (t := s) (fun j _ => hTerm j)
    have hEq : (∑ j ∈ s, (d j • eb j,c j • eb j)) = (a s,b s) := by
      apply Prod.ext
      · simp only [Prod.fst_sum, a]
      · simp only [Prod.snd_sum, b]
    rwa [hEq] at h
  have hNormB (s : Finset ℕ) : ‖b s‖ ^ 2 = ∑ j ∈ s, ‖c j‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), show ⟪b s,b s⟫_ℂ = _ from eb.orthonormal.inner_sum c c s]
    simp only [Complex.conj_mul', map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change ((‖c j‖ : ℂ)^2).re = ‖c j‖^2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hConjugateNorm (z : ℂ) : star z * z = (‖z‖ : ℂ)^2 := Complex.conj_mul' z
  have hPairB (s : Finset ℕ) : (⟪x,b s⟫_ℂ).re = ‖b s‖ ^ 2 := by
    rw [hNormB]
    simp only [b, inner_sum, inner_smul_right]
    change (RCLike.reLm : ℂ →ₗ[ℝ] ℝ) (∑ j ∈ s, c j * ⟪x,eb j⟫_ℂ) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hc : ⟪x,eb j⟫_ℂ = star (c j) := by
      change ⟪x,eb j⟫_ℂ = star (eb.repr x j)
      rw [eb.repr_apply_apply]
      exact (inner_conj_symm x (eb j)).symm
    change (c j * ⟪x,eb j⟫_ℂ).re = _
    rw [hc, mul_comm, hConjugateNorm, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hPairAB (s : Finset ℕ) : (⟪a s,b s⟫_ℂ).re = ∑ j ∈ s, ρ j * ‖c j‖ ^ 2 := by
    rw [show ⟪a s,b s⟫_ℂ = _ from eb.orthonormal.inner_sum d c s]
    change (RCLike.reLm : ℂ →ₗ[ℝ] ℝ) (∑ j ∈ s, star (d j) * c j) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hc : star (d j) * c j = (ρ j : ℂ) * (star (c j) * c j) := by
      simp [d, mul_comm, mul_left_comm]
    change (star (d j) * c j).re = _
    rw [hc, hConjugateNorm, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hWeight (j : ℕ) : γ ^ 2 * ρ j ≤ 1 := by
    change γ ^ 2 * (freq j ^ 2)⁻¹ ≤ 1
    rw [← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos (hpos j)), one_mul]
    exact pow_le_pow_left₀ hγ.le (hgap j) 2
  have hQ (s : Finset ℕ) : γ ^ 2 * (⟪a s,b s⟫_ℂ).re ≤ ‖b s‖ ^ 2 := by
    rw [hPairAB, hNormB, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    calc
      γ ^ 2 * (ρ j * ‖c j‖ ^ 2) = (γ ^ 2 * ρ j) * ‖c j‖ ^ 2 := (mul_assoc _ _ _).symm
      _ ≤ 1 * ‖c j‖ ^ 2 := mul_le_mul_of_nonneg_right (hWeight j) (sq_nonneg _)
      _ = ‖c j‖ ^ 2 := one_mul _
  have hFin (s : Finset ℕ) : γ * ‖b s‖ ≤ ‖w‖ := by
    obtain ⟨⟨z₁,h₁,h₂⟩,⟨z₂,h₃,h₄⟩⟩ := hTB (a s) (b s) (hPartial s)
    let z := WithLp.toLp 2 (z₁,z₂)
    have hz : ‖z‖ ^ 2 = (⟪a s,b s⟫_ℂ).re := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      change ⟪z₁,z₁⟫_ℝ + ⟪z₂,z₂⟫_ℝ = _
      rw [hSym h₁ h₂, hSym h₃ h₄, ι.inner_map_map, ι.inner_map_map]
      exact hsplit (a s) (b s)
    have hzn : γ * ‖z‖ ≤ ‖b s‖ := by
      apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
      rw [mul_pow, hz]
      exact hQ s
    have hRead : ⟪WithLp.toLp 2 (w,(0 : H)),z⟫_ℝ = ‖b s‖ ^ 2 := by
      rw [WithLp.prod_inner_apply]
      change ⟪w,z₁⟫_ℝ + ⟪(0 : H),z₂⟫_ℝ = _
      rw [inner_zero_left, add_zero, hSym hw h₂, ι.inner_map_map, ← hPairB, ← hsplit, hx]
      simp
    have hCS := real_inner_le_norm (WithLp.toLp 2 (w,(0 : H))) z
    rw [hRead, norm_toLp_zero_snd] at hCS
    by_cases hb : ‖b s‖ = 0
    · simp [hb]
    have hbpos : 0 < ‖b s‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb)
    apply (mul_le_mul_iff_right₀ hbpos).mp
    calc
      ‖b s‖ * (γ * ‖b s‖) = γ * ‖b s‖ ^ 2 := by ring
      _ ≤ γ * (‖w‖ * ‖z‖) := mul_le_mul_of_nonneg_left hCS hγ.le
      _ = ‖w‖ * (γ * ‖z‖) := by ring
      _ ≤ ‖w‖ * ‖b s‖ := mul_le_mul_of_nonneg_left hzn (norm_nonneg _)
      _ = ‖b s‖ * ‖w‖ := mul_comm _ _
  have hc : Tendsto b atTop (𝓝 x) := eb.hasSum_repr x
  have ht : Tendsto (fun s : Finset ℕ => γ * ‖b s‖) atTop (𝓝 (γ * ‖x‖)) :=
    tendsto_const_nhds.mul hc.norm
  have hBound := le_of_tendsto ht (Eventually.of_forall hFin)
  have hNorm : ‖x‖ = ‖f‖ := by
    dsimp only [x]
    rw [split.symm.norm_map, norm_toLp_zero_snd]
  simpa only [hNorm] using hBound


open ChernSimonsFunctional FixedConeFamilyBridge

private theorem c1_compact_cone_coordinate_integral
    (C : Representative) {νc : ℝ} (hνc : νc ≠ 0) (z₀ : Circle)
    {φ : Complement C → ℝ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) 1 φ)
    (hs : HasCompactSupport φ) (v₀ : R3) :
    Integrable (patchedConeOrientedCoefficient C νc z₀
      (complementDirectionalDerivative z₀ φ v₀)) (patchedConeMeasure C νc) ∧
      (∫ p, patchedConeOrientedCoefficient C νc z₀
        (complementDirectionalDerivative z₀ φ v₀) p ∂patchedConeMeasure C νc) = 0 := by
  let ext := complementCoordinateExtension C z₀ φ
  have hext : ContDiff ℝ 1 ext := by
    have hsc := hs.comp_isClosedEmbedding
      (complementCoordinateDiffeomorph C z₀).symm.toHomeomorph.isClosedEmbedding
    have hfc := hφ.comp ((complementCoordinateDiffeomorph C z₀).symm.contMDiff.of_le (by simp))
    exact (ContMDiff.extend_zero hsc hfc).contDiff
  have hsExt : HasCompactSupport ext := complementCoordinateExtension_hasCompactSupport C z₀ hs
  have hDerivative : Continuous (fun x : R3 => fderiv ℝ ext x v₀) :=
    ((hext.fderiv_right (m := 0) (by simp)).continuous).clm_apply continuous_const
  have hCoords (p : Complement C) :
      complementDirectionalDerivative z₀ φ v₀ p = fderiv ℝ ext (complementCoordinates C z₀ p) v₀ := by
    have he : ext ∘ complementCoordinates C z₀ = φ :=
      funext (complementCoordinateExtension_apply C z₀ φ)
    unfold complementDirectionalDerivative
    conv_lhs => rw [← he]
    rw [mvfderiv_comp p (hext.differentiable (by simp) _).mdifferentiableAt
      ((complementCoordinates_contMDiff C z₀).mdifferentiable (by simp) p), mvfderiv_eq_fderiv]
    change fderiv ℝ ext _
      (mvfderiv (𝓡 3) (complementCoordinates C z₀) p (complementCoordinateFrame C z₀ p v₀)) = _
    rw [complementCoordinateFrame_velocity]
  have hExtension : complementCoordinateExtension C z₀ (complementDirectionalDerivative z₀ φ v₀) =
      fun x => fderiv ℝ ext x v₀ := by
    funext x
    by_cases hx : x ∈ complementCoordinateOpen C z₀
    · let p := (complementCoordinateDiffeomorph C z₀).symm ⟨x,hx⟩
      have hp : complementCoordinates C z₀ p = x :=
        congrArg Subtype.val ((complementCoordinateDiffeomorph C z₀).apply_symm_apply ⟨x,hx⟩)
      rw [← hp, complementCoordinateExtension_apply]
      exact hCoords p
    · rw [complementCoordinateExtension_zero C z₀ _ hx]
      have hn : x ∉ tsupport ext := fun h => hx (complementCoordinateExtension_tsupport_subset C z₀ hs h)
      rw [fderiv_of_notMem_tsupport ℝ hn, zero_apply]
  have hCon : Continuous (complementDirectionalDerivative z₀ φ v₀) :=
    (hDerivative.comp (complementCoordinates_contMDiff C z₀).continuous).congr (fun p => (hCoords p).symm)
  have hInt := orientedCoefficient_integral z₀ hCon
    (complementDirectionalDerivative_hasCompactSupport z₀ hs v₀)
  obtain ⟨hCone,hTransfer⟩ :=
    patchedConeOrientedCoefficient_integral C hνc z₀
      (complementDirectionalDerivative z₀ φ v₀) hInt.1
  refine ⟨hCone,hTransfer.trans (hInt.2.2.trans ?_)⟩
  rw [hExtension]
  have hDirInt : Integrable (fun x : R3 => fderiv ℝ ext x v₀) volume :=
    hDerivative.integrable_of_hasCompactSupport (hsExt.fderiv_apply ℝ v₀)
  have hZero := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure R3)) (f := fun _ : R3 => (1 : ℝ))
    (f' := fun _ : R3 => (0 : ℝ)) (g := ext) (g' := fun x => fderiv ℝ ext x v₀)
    (v := v₀) (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (by simp) (by simpa using hDirInt)
    (by simpa using hext.continuous.integrable_of_hasCompactSupport hsExt)
    (fun x _ => (hasFDerivAt_const (1 : ℝ) x).hasLineDerivAt v₀)
    (fun x _ => (hext.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v₀)
  simpa using hZero

private def c1_gauge_flux (C : Representative) (νc : ℝ) (z₀ : Circle)
    (η : Complement C → HilbertSU2) (α : ConeSmoothOneForm C HilbertSU2)
    (i : Fin 3) (q : Complement C) : ℝ :=
  ⟪η q, nativeConeCoordinateDensity C νc z₀ q • α q (nativeConeRaisedCoordinate C νc z₀ q i)⟫_ℝ

private theorem c1_gauge_flux_regular (C : Representative) {νc : ℝ} (hνc : νc ≠ 0) (z₀ : Circle)
    (η : Complement C → HilbertSU2) (hη : ContMDiff (𝓡 3) 𝓘(ℝ,HilbertSU2) 1 η)
    (α : ConeSmoothOneForm C HilbertSU2) (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) 1 (c1_gauge_flux C νc z₀ η α i) := by
  let Γ := coneSmoothSectionMultiply C (nativeConeCoordinateDensity C νc z₀)
    (nativeConeCoordinateDensity_contMDiff C hνc z₀)
    (coneSmoothOneFormEvaluate C (fun q => nativeConeRaisedCoordinate C νc z₀ q i)
      (nativeConeRaisedCoordinate_contMDiff C hνc z₀ i) α)
  have hη' := (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 η).mpr hη
  exact hη'.inner_bundle (Γ.contMDiff.of_le (by simp))

private theorem c1_gauge_green_pointwise
    (C : Representative) {νc : ℝ} (hνc : νc ≠ 0) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement C)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement C) => A z.proj z.2))
    (η : Complement C → HilbertSU2) (hη : ContMDiff (𝓡 3) 𝓘(ℝ,HilbertSU2) 1 η)
    (α : ConeSmoothOneForm C HilbertSU2) (p : Complement C) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
    nativeConeOneFormInner C νc z₀ p (cov η p) (α p) +
      ⟪η p, coneSmoothCoordinateDivergence C hνc z₀ cov hcov α p⟫_ℝ =
      (nativeConeCoordinateDensity C νc z₀ p)⁻¹ * ∑ i : Fin 3,
        complementDirectionalDerivative z₀ (c1_gauge_flux C νc z₀ η α i) (Pi.single i 1) p := by
  intro cov hcov
  have hm (i : Fin 3) :
      complementDirectionalDerivative z₀ (c1_gauge_flux C νc z₀ η α i) (Pi.single i 1) p =
      nativeConeCoordinateDensity C νc z₀ p *
        ⟪cov η p (complementCoordinateFrame C z₀ p (Pi.single i 1)),
          α p (nativeConeRaisedCoordinate C νc z₀ p i)⟫_ℝ +
      ⟪η p, cov (fun q => nativeConeCoordinateDensity C νc z₀ q •
        α q (nativeConeRaisedCoordinate C νc z₀ q i)) p
        (complementCoordinateFrame C z₀ p (Pi.single i 1))⟫_ℝ := by
    let Γ := coneSmoothSectionMultiply C (nativeConeCoordinateDensity C νc z₀)
      (nativeConeCoordinateDensity_contMDiff C hνc z₀)
      (coneSmoothOneFormEvaluate C (fun q => nativeConeRaisedCoordinate C νc z₀ q i)
        (nativeConeRaisedCoordinate_contMDiff C hνc z₀ i) α)
    have hg := ((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp Γ.contMDiff).mdifferentiable (by simp)
    have h := hilbertNativeAdjointConnection_inner_derivative (𝓡 3) A hA η Γ p
      (complementCoordinateFrame C z₀ p (Pi.single i 1))
      (hη.mdifferentiable (by simp) p) (hg p)
    change complementDirectionalDerivative z₀ (c1_gauge_flux C νc z₀ η α i) (Pi.single i 1) p =
      ⟪cov η p (complementCoordinateFrame C z₀ p (Pi.single i 1)),
        nativeConeCoordinateDensity C νc z₀ p • α p (nativeConeRaisedCoordinate C νc z₀ p i)⟫_ℝ +
      ⟪η p, cov (fun q => nativeConeCoordinateDensity C νc z₀ q •
        α q (nativeConeRaisedCoordinate C νc z₀ q i)) p
        (complementCoordinateFrame C z₀ p (Pi.single i 1))⟫_ℝ at h
    rw [real_inner_smul_right] at h
    exact h
  rw [nativeConeOneFormInner_coordinate C hνc]
  simp only [coneSmoothCoordinateDivergence_apply, real_inner_smul_right,
    inner_sum, hm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hD := (nativeConeCoordinateDensity_pos C hνc z₀ p).ne'
  have hDistrib (d x y : ℝ) (hd : d ≠ 0) : x + d⁻¹ * y = d⁻¹ * (d * x + y) := by
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  exact hDistrib _ _ _ hD

private theorem c1_zero_form_actual_weak_graph
    (C : Representative) {νc : ℝ} (hνc : 0 < νc) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement C)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement C) => A z.proj z.2))
    (η : Complement C → HilbertSU2) (hη : ContMDiff (𝓡 3) 𝓘(ℝ,HilbertSU2) 1 η)
    (hZero : NativeMemL2 C νc z₀ (nativeZeroForm C η)) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    let rhs : NativeField C := fun p => (0,-cov η p)
    ∀ hRhs : NativeMemL2 C νc z₀ rhs,
      (toH C νc z₀ (nativeZeroForm C η) hZero, toH C νc z₀ rhs hRhs) ∈
        nativeWeakHessianGraph C hνc z₀ A hA hreg := by
  intro cov rhs hRhs u hu
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let v := nativeConeExtendedHessian C hνc.ne' z₀ A hA hreg u
  let μ := patchedConeMeasure C νc
  let f (p : Complement C) := nativeConeOneFormInner C νc z₀ p (cov η p) (u.2 p)
  let g (p : Complement C) := ⟪η p, coneSmoothCoordinateDivergence C hνc.ne' z₀ cov hcov u.2 p⟫_ℝ
  let F (i : Fin 3) := patchedConeOrientedCoefficient C νc z₀
    (complementDirectionalDerivative z₀ (c1_gauge_flux C νc z₀ η u.2 i) (Pi.single i 1))
  have hSupport (i : Fin 3) : HasCompactSupport (c1_gauge_flux C νc z₀ η u.2 i) := by
    apply hu.mono
    intro p hp hZeroCoord
    have hRec := fiberReconstruct_coordinates C hνc.ne' z₀ p (u.1 p,u.2 p)
    change fiberCoordinates C νc z₀ p (u.1 p,u.2 p) = 0 at hZeroCoord
    rw [hZeroCoord] at hRec
    have hPair : (u.1 p,u.2 p) = (0,0) := by
      rw [← hRec]
      simp [fiberReconstruct]
    have hAlpha : u.2 p = 0 := congrArg Prod.snd hPair
    exact hp (by simp [c1_gauge_flux, hAlpha])
  have hF (i : Fin 3) : Integrable (F i) μ ∧ (∫ p, F i p ∂μ) = 0 :=
    c1_compact_cone_coordinate_integral C hνc.ne' z₀
      (c1_gauge_flux_regular C hνc.ne' z₀ η hη u.2 i) (hSupport i) (Pi.single i 1)
  have hSum : (fun p => f p + g p) = fun p => ∑ i : Fin 3, F i p := by
    funext p
    rw [show f p + g p = _ from c1_gauge_green_pointwise C hνc.ne' z₀ A hA hreg η hη u.2 p]
    simp only [F, patchedConeOrientedCoefficient, nativeConeCoordinateDensity, smul_eq_mul, Finset.mul_sum]
  have hL : (fun p => extendedInner C νc z₀ p (rhs p) (smoothNativeField C u p)) = fun p => -f p := by
    funext p
    change ⟪(0 : HilbertSU2),u.1 p⟫_ℝ + coloredCometric C νc z₀ p (-cov η p) (u.2 p) = -f p
    rw [← nativeConeOneFormInner_eq_coloredCometric C hνc.ne']
    simp only [f, nativeConeOneFormInner, inner_zero_left, zero_add, neg_apply,
      inner_neg_left, Finset.sum_neg_distrib]
  have hR : (fun p => extendedInner C νc z₀ p (nativeZeroForm C η p) (smoothNativeField C v p)) = g := by
    funext p
    change g p + coloredCometric C νc z₀ p 0 (v.2 p) = g p
    rw [coloredCometric_frame C hνc.ne']
    simp
  have hTest := smoothNativeField_memL2 C hνc z₀ u hu
  have hTestOut : NativeMemL2 C νc z₀ (smoothNativeField C v) :=
    compactHessian_output_memL2 C hνc z₀ A hA hreg u hu
  have hLInt := native_pairing_integrable C hνc.ne' z₀ rhs (smoothNativeField C u) hRhs hTest
  have hRInt := native_pairing_integrable C hνc.ne' z₀ (nativeZeroForm C η)
    (smoothNativeField C v) hZero hTestOut
  rw [hL] at hLInt
  rw [hR] at hRInt
  have hf : Integrable f μ :=
    hLInt.neg.congr (Eventually.of_forall fun p => neg_neg (f p))
  have hz : (∫ p, f p + g p ∂μ) = 0 := by
    rw [hSum, integral_finsetSum _ (fun i _ => (hF i).1)]
    simp only [(hF _).2, Finset.sum_const_zero]
  rw [integral_add hf hRInt] at hz
  have hGreen : (∫ p, -f p ∂μ) = ∫ p, g p ∂μ := by
    rw [integral_neg]
    exact (eq_neg_of_add_eq_zero_right hz).symm
  change ⟪toH C νc z₀ rhs hRhs,toH C νc z₀ (smoothNativeField C u) hTest⟫_ℝ =
    ⟪toH C νc z₀ (nativeZeroForm C η) hZero,toH C νc z₀ (smoothNativeField C v) hTestOut⟫_ℝ
  rw [toH_inner C hνc.ne', toH_inner C hνc.ne', hL, hR]
  exact hGreen

private theorem actual_lp_norm_sq
    {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure M} {f : M → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ q, ‖f q‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq (hf.toLp f), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with q hq
  rw [hq, real_inner_self_eq_norm_sq]

private def exactType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < (ν : ℝ)) (z₀ : Circle),
  let C := ASDGeometry.endKnot (K := K) true;
  let B := S.boundary true;
  let μ := patchedConeMeasure C (ν : ℝ);
  let Color := SU2HilbertTrace.HilbertSU2;
  let EndR := Lp Color 2 μ;
  let EndH := FixedCone.H C (ν : ℝ);
  let EndT := FixedCone.minimalHessian C hν z₀ B.val B.property.1 B.property.2;
  let EndWeak := FixedCone.nativeWeakHessianGraph C hν z₀ B.val B.property.1 B.property.2;
  let DB := hilbertNativeAdjointConnection (𝓡 3) B.val B.property.1;
  EndT.adjoint = EndT →
  ∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ι : EndR →ₗᵢ[ℝ] EndH) (split : V ≃ₗᵢ[ℝ] WithLp 2 (EndR × EndR)),
    (∀ f : EndR, (fun q : Complement C => ι f q) =ᵐ[μ]
      fun q => FixedCone.zeroFormInclusion (f q)) →
    (∀ f : V, split ((Complex.I : ℂ) • f) = WithLp.toLp 2 (-(split f).snd, (split f).fst)) →
    let scalarSquared := fun (x y : EndR) =>
      ∃ z : EndH, (ι x,z) ∈ EndT.graph ∧ (z,ι y) ∈ EndT.graph;
    ∀ (TB : V →ₗ.[ℂ] V) (eb : HilbertBasis ℕ ℂ V) (freq : ℕ → ℝ) (γ : ℝ),
      0 < γ → (∀ j, γ ≤ freq j) →
      (∀ x y : V, (x,y) ∈ TB.graph ↔
        scalarSquared (split x).fst (split y).fst ∧ scalarSquared (split x).snd (split y).snd) →
      (∀ j, (eb j, ((freq j : ℂ)^2) • eb j) ∈ TB.graph) →
      (∀ (f : EndR) (w : EndH), (ι f,w) ∈ EndWeak →
        (ι f,w) ∈ EndT.graph ∧ γ * ‖f‖ ≤ ‖w‖) ∧
      ∀ (η : Complement C → Color), ContMDiff (𝓡 3) 𝓘(ℝ,Color) 1 η →
        (∃ M : ℝ, ∀ q, ‖η q‖ ≤ M) →
        let rhs : FixedCone.NativeField C := fun q => (0, -(DB η q));
        ∃ hη : MemLp η 2 μ,
          ∀ hRhs : FixedCone.NativeMemL2 C (ν : ℝ) z₀ rhs,
            let y := FixedCone.toH C (ν : ℝ) z₀ rhs hRhs;
            (ι (hη.toLp η),y) ∈ EndT.graph ∧
            γ ^ 2 * (∫ q, ‖η q‖ ^ 2 ∂μ) ≤
              ∫ q, ‖FixedCone.fieldCoordinates C (ν : ℝ) z₀ rhs q‖ ^ 2 ∂μ

theorem the_actual_outgoing_native_scalar_graph_has_its_original_gap : exactType.{u,v} := by
  classical
  intro K disk ν omega S hν z₀ C B μ Color EndR EndH EndT EndWeak DB hSelf
    V _ _ _ ι split hι _hRotate scalarSquared TB eb freq γ hγ hGap hTwoSlots hEig
  have hGraph : (EndT.graph : Set (EndH × EndH)) = EndWeak := by
    have he : EndT = FixedCone.maximalHessian C hν z₀ B.val B.property.1 B.property.2 :=
      hSelf.symm.trans (native_minimalHessian_adjoint_eq_maximal C hν z₀ B.val B.property.1 B.property.2)
    rw [he]
    exact maximalHessian_graph C hν z₀ B.val B.property.1 B.property.2
  have hDense : Dense (EndT.domain : Set EndH) :=
    minimalHessian_dense_domain C hν z₀ B.val B.property.1 B.property.2
  have hAdjGraph : EndT.graph.adjoint = EndT.graph := by
    rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hDense, hSelf]
  have hSym {a b c d : EndH} (hab : (a,b) ∈ EndT.graph) (hcd : (c,d) ∈ EndT.graph) :
      ⟪b,c⟫_ℝ = ⟪a,d⟫_ℝ := by
    have hMem : (a,b) ∈ EndT.graph.adjoint := hAdjGraph.symm ▸ hab
    have h := sub_eq_zero.mp ((Submodule.mem_adjoint_iff EndT.graph (a,b)).mp hMem c d hcd)
    change ⟪d,a⟫_ℝ = ⟪c,b⟫_ℝ at h
    exact (real_inner_comm c b).trans (h.symm.trans (real_inner_comm a d))
  have hCoercive (f : EndR) (w : EndH) (hw : (ι f,w) ∈ EndWeak) :
      (ι f,w) ∈ EndT.graph ∧ γ * ‖f‖ ≤ ‖w‖ := by
    have hm : (ι f,w) ∈ EndT.graph := by
      change (ι f,w) ∈ (EndT.graph : Set (EndH × EndH))
      rw [hGraph]
      exact hw
    exact ⟨hm,same_squared_graph_coercive EndT ι split (fun h₁ h₂ => hSym h₁ h₂)
      TB eb freq γ hγ hGap (fun x y hxy => (hTwoSlots x y).mp hxy) hEig f w hm⟩
  refine ⟨hCoercive, ?_⟩
  intro η hη hBound rhs
  obtain ⟨M,hM⟩ := hBound
  let : IsFiniteMeasure μ := patchedConeMeasure_isFinite C hν
  have hMem : MemLp η 2 μ :=
    MemLp.of_bound hη.continuous.aestronglyMeasurable M (Eventually.of_forall hM)
  have hz : NativeMemL2 C (ν : ℝ) z₀ (nativeZeroForm C η) :=
    nativeZeroForm_memL2 C hν z₀ hη.continuous M hM
  have hIncluded : ι (hMem.toLp η) = toH C (ν : ℝ) z₀ (nativeZeroForm C η) hz := by
    apply Lp.ext
    filter_upwards [hι (hMem.toLp η), hMem.coeFn_toLp, toH_ae C (ν : ℝ) z₀ (nativeZeroForm C η) hz] with
      q hIncl hEta hToH
    rw [hIncl, hEta, hToH]
    exact congrFun (nativeZeroForm_coordinates C (ν : ℝ) z₀ η).symm q
  refine ⟨hMem, ?_⟩
  intro hRhs y
  have hw : (ι (hMem.toLp η),y) ∈ EndWeak := by
    rw [hIncluded]
    exact c1_zero_form_actual_weak_graph C hν z₀ B.val B.property.1 B.property.2 η hη hz hRhs
  obtain ⟨hy,hEstimate⟩ := hCoercive (hMem.toLp η) y hw
  refine ⟨hy,?_⟩
  have hL := actual_lp_norm_sq hMem
  have hR : ‖y‖ ^ 2 = ∫ q, ‖fieldCoordinates C (ν : ℝ) z₀ rhs q‖ ^ 2 ∂μ :=
    actual_lp_norm_sq hRhs
  rw [← hL, ← hR, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hγ.le (norm_nonneg _)) hEstimate 2

end KnotHolonomy.ProofExecution20261113.OriginalASDOutgoingNativeScalarGraphHasItsActualGap
