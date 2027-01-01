import KnotHolonomy.ContractRevision20261020.NativeFrozenHodgePerturbationKernel
import KnotHolonomy.ContractRevision20261020.NativeBesselSquaredCommutator

/-! A genuine variable-coefficient H²-to-H³ Hodge gain for the SAME
six scalar distributions. Smallness concerns only the actual compact
coefficient amplitudes. Their finite derivative costs are derived, and
the exact BP² commutator is retained as an H¹ correction. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function MeasureTheory TemperedDistribution
open scoped Topology ContDiff BesselPotentialSpace SchwartzMap LineDeriv BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

theorem nativeFiniteCompactComplex_fderiv_bound
    (eps : Fin 3 → Fin 6 → Model 4 → ℂ)
    (heps : ∀ r j, ContDiff ℝ ∞ (eps r j))
    (hc : ∀ r j, HasCompactSupport (eps r j)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r j x, ‖fderiv ℝ (eps r j) x‖ ≤ D := by
  choose R hR using fun p : Fin 3 × Fin 6 =>
    ((hc p.1 p.2).fderiv ℝ).exists_bound_of_continuous
      ((heps p.1 p.2).continuous_fderiv (by simp))
  refine ⟨∑ p : Fin 3 × Fin 6, |R p|,
    Finset.sum_nonneg (fun p _ => abs_nonneg _),?_⟩
  intro r j x
  exact (hR (r,j) x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun p _ => abs_nonneg (R p)) (Finset.mem_univ (r,j))))

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The actual small Hodge defect regularizes the same H⁰ weak solution
when its genuine Bianchi source is H⁰ and the retained correction is H¹. -/
theorem nativeFrozenHodge_smallDefect_gain
    (A : Model 4 ≃L[ℝ] Model 4) (sigma : ℂ) (hsigma : sigma = 1 ∨ sigma = -1)
    (eps : Fin 3 → Fin 6 → Model 4 → ℂ)
    (heps : ∀ r j, ContDiff ℝ ∞ (eps r j)) (hc : ∀ r j, HasCompactSupport (eps r j))
    (C : ℝ) (hC : 0 ≤ C) (hamp : ∀ r j x, ‖eps r j x‖ ≤ C)
    (hsmall₀ : nativeBesselMatrixSize (Fin 6) NativeFrozenDefectIndex *
      nativeFrozenHodgeSymbolBound A * C < 1)
    (hsmall₁ : nativeBesselMatrixSize (Fin 6) NativeFrozenDefectIndex *
      nativeFrozenHodgeSymbolBound A * nativeBesselMultiplierAmplitudeConstant (Fin 4) * C < 1)
    (u : Fin 6 → 𝓢'(Model 4,W)) (hu : ∀ i, MemSobolev 0 2 (u i))
    (hd : ∀ i j k, MemSobolev 0 2 (nativeFrameExteriorTwo (nativeFrozenStandardDirections A)
      (nativeAlternatingPairFamily u) i j k))
    (Z : Fin 3 → 𝓢'(Model 4,W)) (hZ : ∀ r, MemSobolev 1 2 (Z r))
    (hdefect : nativeFrameASDDefect sigma (nativeAlternatingPairFamily u) =
      (fun r => ∑ j : Fin 6, smulLeftCLM W (eps r j) (u j)) + Z) :
    ∀ i, MemSobolev 1 2 (u i) := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  obtain ⟨D,hD0,hD⟩ := nativeFiniteCompactComplex_fderiv_bound eps heps hc
  let B : Fin 4 → ℝ := fun d => D*‖b d‖
  have hB (d : Fin 4) : 0 ≤ B d := mul_nonneg hD0 (norm_nonneg _)
  have hgrad (i j : Fin 6) (q : NativeFrozenDefectIndex) (d : Fin 4) (x : Model 4) :
      ‖fderiv ℝ (nativeFrozenHodgeEpsilon eps i j q) x (b d)‖ ≤ B d := by
    change ‖fderiv ℝ (eps q.2.2 j) x (b d)‖ ≤ D*‖b d‖
    exact ((fderiv ℝ (eps q.2.2 j) x).le_opNorm (b d)).trans
      (mul_le_mul_of_nonneg_right (hD q.2.2 j x) (norm_nonneg _))
  let f : Fin 6 → 𝓢'(Model 4,W) := fun i =>
    (fourierMultiplierCLM W (nativeFrozenResolventSymbol A) (u i) -
      nativeBesselLaplacianFactor • nativeFrozenBianchiResolved A sigma (nativeAlternatingPairFamily u)
        (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i)) +
    nativeFrozenDefectResolved A sigma Z (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i)
  have hf (i : Fin 6) : MemSobolev 1 2 (f i) :=
    ((nativeFrozenResolvent_memSobolev_one A (u i) (hu i)).sub
      ((nativeFrozenBianchiResolved_memSobolev_one A sigma (nativeAlternatingPairFamily u)
        hd _ _).smul nativeBesselLaplacianFactor)).add
      (nativeFrozenDefectResolved_memSobolev_one A sigma Z hZ _ _)
  let ub : Fin 6 → H^{0}(Model 4,W) := fun i => (hu i).toBesselPotentialSpace
  let fb : Fin 6 → H^{1}(Model 4,W) := fun i => (hf i).toBesselPotentialSpace
  have hequation (i : Fin 6) : (ub i).toDistr =
      (∑ j : Fin 6, ∑ q : NativeFrozenDefectIndex,
        fourierMultiplierCLM W (nativeFrozenHodgeSymbol A sigma i j q)
          (smulLeftCLM W (nativeFrozenHodgeEpsilon eps i j q) (ub j).toDistr)) + (fb i).toDistr := by
    change u i = _ + f i
    have h := nativeFrozenHodge_resolvent_identity A sigma hsigma
      (nativeAlternatingPairFamily u) (nativeAlternatingPairFamily_diagonal u)
      (nativeAlternatingPairFamily_skew u) (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i)
    simp only [nativeAlternatingPairFamily_pair] at h
    rw [hdefect,nativeFrozenDefectResolved_add,nativeFrozenDefectResolved_matrix] at h
    calc
      u i = _ := h
      _ = _ := by dsimp only [f,ub,MemSobolev.toBesselPotentialSpace]; abel
  obtain ⟨v,hv⟩ := nativeBesselMatrixPerturbation_regularizes b
    (nativeFrozenHodgeSymbol A sigma) (nativeFrozenHodgeEpsilon eps)
    (nativeFrozenHodgeSymbol_temperate A sigma)
    (fun i j q => (hc q.2.2 j).hasTemperateGrowth (heps q.2.2 j))
    (nativeFrozenHodgeSymbolBound A) C (nativeFrozenHodgeSymbolBound_nonneg A) hC
    (nativeFrozenHodgeSymbol_norm_le A sigma hsigma) (fun i j q x => hamp q.2.2 j x)
    B hB hgrad hsmall₀ hsmall₁ fb ub hequation
  intro i
  have h := (v i).memSobolev_toDistr
  rw [hv i] at h
  exact h

theorem nativeBesselAlternatingPairFamily
    (s : ℝ) (u : Fin 6 → 𝓢'(Model 4,W)) (i j : Fin 4) :
    nativeAlternatingPairFamily (fun k => besselPotential (Model 4) W s (u k)) i j =
      besselPotential (Model 4) W s (nativeAlternatingPairFamily u i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [nativeAlternatingPairFamily,map_zero,map_neg]

theorem nativeBesselFrameExteriorTwo
    (s : ℝ) (v : Fin 4 → Model 4) (u : Fin 6 → 𝓢'(Model 4,W)) (i j k : Fin 4) :
    nativeFrameExteriorTwo v
      (nativeAlternatingPairFamily (fun l => besselPotential (Model 4) W s (u l))) i j k =
      besselPotential (Model 4) W s
        (nativeFrameExteriorTwo v (nativeAlternatingPairFamily u) i j k) := by
  simp only [nativeFrameExteriorTwo,nativeBesselAlternatingPairFamily,
    map_add,map_sub,nativeBesselPotential_lineDeriv_comm]

theorem nativeBesselFrameASDDefect
    (s : ℝ) (sigma : ℂ) (u : Fin 6 → 𝓢'(Model 4,W)) (r : Fin 3) :
    nativeFrameASDDefect sigma
      (nativeAlternatingPairFamily (fun l => besselPotential (Model 4) W s (u l))) r =
      besselPotential (Model 4) W s (nativeFrameASDDefect sigma (nativeAlternatingPairFamily u) r) := by
  fin_cases r <;>
    simp [nativeFrameASDDefect,nativeBesselAlternatingPairFamily,map_add,map_smul]

/-- Actual H²-to-H³ gain. BP² is applied to the SAME coefficient family;
its exact coefficient commutator is the H¹ remainder used above. Thus
the conclusion concerns the original u, not a conditional replacement. -/
theorem nativeFrozenHodge_compactDefect_gain_two_to_three
    (A : Model 4 ≃L[ℝ] Model 4) (sigma : ℂ) (hsigma : sigma = 1 ∨ sigma = -1)
    (eps : Fin 3 → Fin 6 → Model 4 → ℂ)
    (heps : ∀ r j, ContDiff ℝ ∞ (eps r j)) (hc : ∀ r j, HasCompactSupport (eps r j))
    (C : ℝ) (hC : 0 ≤ C) (hamp : ∀ r j x, ‖eps r j x‖ ≤ C)
    (hsmall₀ : nativeBesselMatrixSize (Fin 6) NativeFrozenDefectIndex *
      nativeFrozenHodgeSymbolBound A * C < 1)
    (hsmall₁ : nativeBesselMatrixSize (Fin 6) NativeFrozenDefectIndex *
      nativeFrozenHodgeSymbolBound A * nativeBesselMultiplierAmplitudeConstant (Fin 4) * C < 1)
    (u : Fin 6 → 𝓢'(Model 4,W)) (hu : ∀ i, MemSobolev 2 2 (u i))
    (hd : ∀ i j k, MemSobolev 2 2 (nativeFrameExteriorTwo (nativeFrozenStandardDirections A)
      (nativeAlternatingPairFamily u) i j k))
    (hdefect : nativeFrameASDDefect sigma (nativeAlternatingPairFamily u) =
      fun r => ∑ j : Fin 6, smulLeftCLM W (eps r j) (u j)) :
    ∀ i, MemSobolev 3 2 (u i) := by
  let v : Fin 6 → 𝓢'(Model 4,W) := fun i => besselPotential (Model 4) W 2 (u i)
  have hv (i : Fin 6) : MemSobolev 0 2 (v i) :=
    memSobolev_besselPotential_iff.mpr (by simpa only [add_zero] using hu i)
  have hvd (i j k : Fin 4) : MemSobolev 0 2
      (nativeFrameExteriorTwo (nativeFrozenStandardDirections A) (nativeAlternatingPairFamily v) i j k) := by
    change MemSobolev 0 2 (nativeFrameExteriorTwo (nativeFrozenStandardDirections A)
      (nativeAlternatingPairFamily (fun l => besselPotential (Model 4) W 2 (u l))) i j k)
    rw [nativeBesselFrameExteriorTwo]
    exact memSobolev_besselPotential_iff.mpr (by simpa only [add_zero] using hd i j k)
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let Z : Fin 3 → 𝓢'(Model 4,W) := fun r =>
    ∑ j : Fin 6, nativeBesselTwoCoefficientCommutator b (eps r j) (u j)
  have hZ (r : Fin 3) : MemSobolev 1 2 (Z r) :=
    nativeSobolev_finsetSum Finset.univ 1 _ (fun j _ =>
      nativeBesselTwoCoefficientCommutator_memSobolev_one b (eps r j) (heps r j) (hc r j)
        (u j) (hu j))
  have hvdefect : nativeFrameASDDefect sigma (nativeAlternatingPairFamily v) =
      (fun r => ∑ j : Fin 6, smulLeftCLM W (eps r j) (v j)) + Z := by
    funext r
    change nativeFrameASDDefect sigma
      (nativeAlternatingPairFamily (fun l => besselPotential (Model 4) W 2 (u l))) r = _
    rw [nativeBesselFrameASDDefect,congrFun hdefect r,map_sum]
    have hterm (j : Fin 6) :
        besselPotential (Model 4) W 2 (smulLeftCLM W (eps r j) (u j)) =
          smulLeftCLM W (eps r j) (besselPotential (Model 4) W 2 (u j)) +
            nativeBesselTwoCoefficientCommutator b (eps r j) (u j) :=
      nativeBesselPotential_two_smulLeft b (eps r j)
        ((hc r j).hasTemperateGrowth (heps r j)) (u j)
    simp only [hterm,Finset.sum_add_distrib,Pi.add_apply,v,Z]
  have hgain := nativeFrozenHodge_smallDefect_gain A sigma hsigma eps heps hc
    C hC hamp hsmall₀ hsmall₁ v hv hvd Z hZ hvdefect
  intro i
  have h : MemSobolev (2+1 : ℝ) 2 (u i) := memSobolev_besselPotential_iff.mp (hgain i)
  simpa only [show (2+1 : ℝ) = 3 by norm_num] using h

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
