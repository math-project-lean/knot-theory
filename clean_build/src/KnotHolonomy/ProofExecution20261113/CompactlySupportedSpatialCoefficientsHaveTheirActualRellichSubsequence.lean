import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.SpatialRellich

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ENNReal BigOperators SchwartzMap LineDeriv InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.CompactlySupportedSpatialCoefficientsHaveTheirActualRellichSubsequence

def ExpectedWholeB2397 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let μ := (volume : Measure E)
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  ∀ (S : Set E), IsCompact S →
    ∀ (f : ℕ → E → ℝ),
      (∀ j, ContDiff ℝ ∞ (f j) ∧ support (f j) ⊆ S) →
      ∀ (h : ∀ j, MemLp (f j) 2 μ)
        (hd : ∀ j i, MemLp (fun w : E => fderiv ℝ (f j) w (basis i)) 2 μ),
        (∃ C : ℝ, ∀ j, ‖(h j).toLp (f j)‖ +
          (∑ i : Fin 3, ‖(hd j i).toLp (fun w : E => fderiv ℝ (f j) w (basis i))‖) ≤ C) →
        ∃ (φ : ℕ → ℕ) (v : Lp ℝ 2 μ), StrictMono φ ∧
          Tendsto (fun j => (h (φ j)).toLp (f (φ j))) atTop (𝓝 v)


open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.FixedConeFamilyBridge
open SU2OneForm SpatialHessian

private abbrev scalarL2 := Lp ℝ 2 (volume : Measure Spatial)

private def unitDirection : ComplexForm :=
  PiLp.single 2 (0 : Fin 4) (PiLp.single (β := fun _ : Fin 3 => ℂ) 2 0 1)

private theorem norm_unitDirection : ‖unitDirection‖ = 1 := by
  simp [unitDirection, PiLp.norm_single]

private def encode : ℝ →L[ℝ] ComplexForm :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight unitDirection

private def decode : ComplexForm →L[ℝ] ℝ := innerSL ℝ unitDirection

private theorem encode_norm_le : ‖encode‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  change ‖a • unitDirection‖ ≤ 1 * ‖a‖
  rw [norm_smul, norm_unitDirection, mul_one, one_mul]

private theorem decode_encode (a : ℝ) : decode (encode a) = a := by
  change inner ℝ unitDirection (a • unitDirection) = a
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_unitDirection, one_pow, mul_one]

private def encodeLp : scalarL2 →L[ℝ] SpatialL2 := encode.compLpL 2 volume

private def decodeLp : SpatialL2 →L[ℝ] scalarL2 := decode.compLpL 2 volume

private theorem decodeLp_encodeLp (u : scalarL2) : decodeLp (encodeLp u) = u := by
  apply Lp.ext
  filter_upwards [decode.coeFn_compLpL (encodeLp u), encode.coeFn_compLpL u] with x hd he
  rw [show decodeLp (encodeLp u) x = decode (encodeLp u x) from hd,
    show encodeLp u x = encode (u x) from he, decode_encode]

private theorem norm_encodeLp_le (u : scalarL2) : ‖encodeLp u‖ ≤ ‖u‖ := by
  calc
    ‖encodeLp u‖ ≤ ‖encode‖ * ‖u‖ := encode.norm_compLp_le u
    _ ≤ ‖u‖ := by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right encode_norm_le (norm_nonneg u)

/-- The original compactly supported coefficient, inserted into one Hilbert direction. -/
private def encodedSchwartz (S : Set Spatial) (hS : IsCompact S) (f : Spatial → ℝ)
    (hf : ContDiff ℝ ∞ f) (hs : support f ⊆ S) : 𝓢(Spatial, ComplexForm) :=
  SchwartzMap.postcompCLM encode ((HasCompactSupport.of_support_subset_isCompact hS hs).toSchwartzMap hf)

private theorem encodedSchwartz_apply (S : Set Spatial) (hS : IsCompact S) (f : Spatial → ℝ)
    (hf : ContDiff ℝ ∞ f) (hs : support f ⊆ S) (x : Spatial) :
    encodedSchwartz S hS f hf hs x = encode (f x) := rfl

private theorem encodedSchwartz_value (S : Set Spatial) (hS : IsCompact S) (f : Spatial → ℝ)
    (hf : ContDiff ℝ ∞ f) (hs : support f ⊆ S) (h : MemLp f 2 volume) :
    EuclideanDerivatives.value (EuclideanSchwartzCore.lift (encodedSchwartz S hS f hf hs)) =
      encodeLp (h.toLp f) := by
  rw [EuclideanSchwartzCore.value_lift]
  apply Lp.ext
  filter_upwards [(encodedSchwartz S hS f hf hs).coeFn_toLp 2 volume,
    encode.coeFn_compLpL (h.toLp f), h.coeFn_toLp] with x hl he hx
  change (encodedSchwartz S hS f hf hs).toLp 2 volume x = encodeLp (h.toLp f) x
  rw [hl, show encodeLp (h.toLp f) x = encode (h.toLp f x) from he, hx, encodedSchwartz_apply]

private theorem encodedSchwartz_derivative (S : Set Spatial) (hS : IsCompact S)
    (f : Spatial → ℝ) (hf : ContDiff ℝ ∞ f) (hs : support f ⊆ S) (m : Spatial)
    (h : MemLp (fun x => fderiv ℝ f x m) 2 volume) :
    EuclideanDerivatives.derivative m (EuclideanSchwartzCore.lift (encodedSchwartz S hS f hf hs)) =
      encodeLp (h.toLp (fun x => fderiv ℝ f x m)) := by
  rw [EuclideanSchwartzCore.derivative_lift]
  let a := encodedSchwartz S hS f hf hs
  let d := fun x => fderiv ℝ f x m
  have hderiv (x : Spatial) : fderiv ℝ a x = encode.comp (fderiv ℝ f x) :=
    (encode.hasFDerivAt.comp x ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt)).fderiv
  apply Lp.ext
  filter_upwards [(∂_{m} a).coeFn_toLp 2 volume, encode.coeFn_compLpL (h.toLp d),
    h.coeFn_toLp] with x hl he hx
  change (∂_{m} a).toLp 2 volume x = encodeLp (h.toLp d) x
  rw [hl, show encodeLp (h.toLp d) x = encode (h.toLp d x) from he, hx,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, hderiv, ContinuousLinearMap.comp_apply]

private theorem norm_spatialCoefficient_le (j : Fin 3) (v : SpatialL2) :
    ‖(spatialCoefficient j).compLp v‖ ≤ ‖v‖ := by
  have hnorm : ‖spatialCoefficient j‖ ≤ 1 := by
    have h := norm_complexClifford_le (EuclideanSpace.basisFun (Fin 3) ℝ j)
    simpa only [spatialCoefficient, (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one j] using h
  calc
    _ ≤ ‖spatialCoefficient j‖ * ‖v‖ := (spatialCoefficient j).norm_compLp_le v
    _ ≤ ‖v‖ := by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)

private def valueReal : SpatialH1 →L[ℝ] SpatialL2 :=
  (EuclideanDerivatives.value (E := Spatial) (F := ComplexForm)).restrictScalars ℝ

/-- The space on which the actual value has the common compact support. -/
private def supportedH1 (S : Set Spatial) : Submodule ℝ SpatialH1 where
  carrier := {u | ∀ᵐ x ∂(volume : Measure Spatial), x ∉ S → valueReal u x = 0}
  zero_mem' := by
    change ∀ᵐ x ∂(volume : Measure Spatial), x ∉ S → valueReal 0 x = 0
    rw [map_zero]
    exact (Lp.coeFn_zero ComplexForm 2 volume).mono fun _ hx _ => hx
  add_mem' := by
    intro u v hu hv
    change ∀ᵐ x ∂(volume : Measure Spatial), x ∉ S → valueReal (u + v) x = 0
    rw [map_add]
    filter_upwards [hu, hv, Lp.coeFn_add (valueReal u) (valueReal v)] with x hx hy hadd hout
    rw [hadd]
    change valueReal u x + valueReal v x = 0
    rw [hx hout, hy hout, add_zero]
  smul_mem' := by
    intro c u hu
    change ∀ᵐ x ∂(volume : Measure Spatial), x ∉ S → valueReal (c • u) x = 0
    rw [map_smul]
    filter_upwards [hu, Lp.coeFn_smul c (valueReal u)] with x hx hsmul hout
    rw [hsmul]
    change c • valueReal u x = 0
    rw [hx hout, smul_zero]

/-- Spatial Rellich compactness yields a strong subsequence of the original scalar coefficients. -/
theorem compactly_supported_spatial_coefficients_have_their_actual_rellich_subsequence :
    ExpectedWholeB2397 := by
  intro S hS f hf h hd hbound
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  obtain ⟨C, hC⟩ := hbound
  let a (j : ℕ) := encodedSchwartz S hS (f j) (hf j).1 (hf j).2
  let u (j : ℕ) : SpatialH1 := EuclideanSchwartzCore.lift (a j)
  have hvalue (j : ℕ) : valueReal (u j) = encodeLp ((h j).toLp (f j)) :=
    encodedSchwartz_value S hS (f j) (hf j).1 (hf j).2 (h j)
  have hderiv (j : ℕ) (i : Fin 3) :
      EuclideanDerivatives.derivative (basis i) (u j) =
        encodeLp ((hd j i).toLp (fun x => fderiv ℝ (f j) x (basis i))) :=
    encodedSchwartz_derivative S hS (f j) (hf j).1 (hf j).2 (basis i) (hd j i)
  have hprincipal (j : ℕ) :
      ‖spatialH1Operator (u j)‖ ≤
        ∑ i : Fin 3, ‖(hd j i).toLp (fun x => fderiv ℝ (f j) x (basis i))‖ := by
    rw [spatialH1Operator_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    change ‖(spatialCoefficient i).compLp (EuclideanDerivatives.derivative (basis i) (u j))‖ ≤ _
    rw [hderiv]
    exact (norm_spatialCoefficient_le i _).trans (norm_encodeLp_le _)
  let M := max 1 ((2 * Real.pi)⁻¹)
  have huBound (j : ℕ) : ‖u j‖ ≤ M * C := by
    let F := (h j).toLp (f j)
    let G := ∑ i : Fin 3, ‖(hd j i).toLp (fun x => fderiv ℝ (f j) x (basis i))‖
    have hG : 0 ≤ G := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hv : ‖valueReal (u j)‖ ≤ ‖F‖ := by
      rw [hvalue]
      exact norm_encodeLp_le F
    calc
      ‖u j‖ ≤ ‖valueReal (u j)‖ + (2 * Real.pi)⁻¹ * ‖spatialH1Operator (u j)‖ :=
        flat_graph_estimate (u j)
      _ ≤ ‖F‖ + (2 * Real.pi)⁻¹ * G :=
        add_le_add hv (mul_le_mul_of_nonneg_left (hprincipal j) (by positivity))
      _ ≤ M * (‖F‖ + G) := by
        rw [mul_add]
        have hF : ‖F‖ ≤ M * ‖F‖ := by
          simpa only [one_mul] using
            (mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) ((2 * Real.pi)⁻¹)) (norm_nonneg F))
        exact add_le_add hF
          (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ((2 * Real.pi)⁻¹)) hG)
      _ ≤ M * C :=
        mul_le_mul_of_nonneg_left (hC j) (zero_le_one.trans (le_max_left _ _))
  have huSupp (j : ℕ) : u j ∈ supportedH1 S := by
    change ∀ᵐ x ∂(volume : Measure Spatial), x ∉ S → valueReal (u j) x = 0
    rw [hvalue]
    filter_upwards [encode.coeFn_compLpL ((h j).toLp (f j)), (h j).coeFn_toLp]
      with x he hx hout
    have hz : f j x = 0 := by
      by_contra hne
      exact hout ((hf j).2 hne)
    rw [show encodeLp ((h j).toLp (f j)) x = encode ((h j).toLp (f j) x) from he,
      hx, hz, map_zero]
  let L := (supportedH1 S).subtypeL
  let v (j : ℕ) : supportedH1 S := ⟨u j, huSupp j⟩
  let W := valueReal.comp L
  have hW : IsCompactOperator W :=
    spatialRellich_of_fixed_support L S hS (fun z => z.property)
  have hcompact := hW.isCompact_closure_image_closedBall (M * C)
  have hmem (j : ℕ) : W (v j) ∈ closure (W '' Metric.closedBall 0 (M * C)) := by
    apply subset_closure
    exact ⟨v j, (mem_closedBall_zero_iff).2 (huBound j), rfl⟩
  obtain ⟨z, _, φ, hφ, hlim⟩ := hcompact.tendsto_subseq hmem
  have hrecover (j : ℕ) : decodeLp (W (v j)) = (h j).toLp (f j) := by
    change decodeLp (valueReal (u j)) = _
    rw [hvalue, decodeLp_encodeLp]
  have hdecoded : Tendsto (fun j => decodeLp (W (v (φ j)))) atTop (𝓝 (decodeLp z)) :=
    (decodeLp.continuous.continuousAt (x := z)).tendsto.comp hlim
  exact ⟨φ, decodeLp z, hφ, by simpa only [hrecover] using hdecoded⟩
end KnotHolonomy.ProofExecution20261113.CompactlySupportedSpatialCoefficientsHaveTheirActualRellichSubsequence
