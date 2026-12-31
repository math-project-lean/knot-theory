import KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarOneFormHasItsActualGlobalPrimitive
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeOrthonormalFrame
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframe
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent

noncomputable section

open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ContinuousMap InnerProductSpace ENNReal
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SingularAnalysis SphereIntegration FlatCorrespondence
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalClosedAndWeaklyCoclosedEndScalarFormVanishes

set_option linter.unusedVariables false in
def ExpectedWholeB2342 : Prop :=
  let E3 := EuclideanSpace ℝ (Fin 3)
  let E := ℝ × E2
  ∀ (K : Representative) (n : ℕ) (p₀ : S3)
    (a : ∀ p : S3, TangentSpace (𝓡 3) p →L[ℝ] ℝ)
    (radius : Circle → ℝ) (aTube : Circle → E → E →L[ℝ] ℝ),
    0 < n →
    let Reg : Set S3 := (range K)ᶜ
    let chart := fun p : S3 => extChartAt (𝓡 3) p
    let U := fun s : Circle =>
      Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) (radius s)
    let Φ := fun (s : Circle) (x : E) =>
      tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
    let R := fun (c : CompatibleCover.deckSubgroup n) (x : E) =>
      (x.1, CompatibleCover.normalRotation c.val x.2)
    (∀ p ∈ Reg,
      let e := chart p
      let coeff : E3 → E3 →L[ℝ] ℝ := fun x : E3 =>
        (a (e.symm x)).comp (mfderiv 𝓘(ℝ,E3) (𝓡 3) e.symm x)
      ∃ B : Set E3, IsOpen B ∧ Convex ℝ B ∧ e p ∈ B ∧ B ⊆ e.target ∧
        (∀ x ∈ B, e.symm x ∈ Reg) ∧ ContDiffOn ℝ ∞ coeff B ∧
        ∀ x ∈ B, ∀ v w : E3, fderiv ℝ coeff x v w = fderiv ℝ coeff x w v) →
    (∀ s,
      0 < radius s ∧ radius s ≤ tubeRadius K ∧
      ContDiffOn ℝ ∞ (aTube s) (U s) ∧
      (∀ x ∈ U s, ∀ v w : E, fderiv ℝ (aTube s) x v w = fderiv ℝ (aTube s) x w v) ∧
      (∀ c x, x ∈ U s → ∀ v : E, aTube s (R c x) (R c v) = aTube s x v) ∧
      (∀ x ∈ U s, x.2 ≠ 0 → ∀ v : E,
        aTube s x v = a (Φ s x) (mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))) →
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let μ := patchedConeMeasure K (n : ℝ)
    let frame := fun q (i : Fin 3) => mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : P → S3) q (patchedConeFrame K (n : ℝ) 1 q i)
    let readForm := fun q : P =>
      (WithLp.toLp 2 (fun i : Fin 3 => a q.val (frame q i)) : E3)
    let readDerivative := fun (f : C(S3, ℝ)) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 3 =>
        mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f q.val (frame q i)) : E3)
    MemLp readForm 2 μ →
    (∀ f : C(S3, ℝ), ContMDiffOn (𝓡 3) 𝓘(ℝ,ℝ) ∞ f Reg →
      (∀ s, ContDiffOn ℝ ∞ (fun x => f (Φ s x)) (U s)) →
      MemLp (readDerivative f) 2 μ →
      (∫ q, ⟪readForm q, readDerivative f q⟫_ℝ ∂μ) = 0) →
    (∀ᵐ q ∂μ, readForm q = 0) ∧ ∀ᵐ q ∂μ, a q.val = 0

/-- The same closed and weakly coclosed scalar form vanishes in the actual end measure. -/
theorem the_same_original_closed_and_weakly_coclosed_end_scalar_form_vanishes : ExpectedWholeB2342 := by
  intro K n p₀ a radius aTube hn Reg chart U Φ R hReg hTube P μ frame readForm readDerivative
    hLp hWeak
  obtain ⟨g, ⟨_, hgRegular, hgDerivative, hgTube⟩, _⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarOneFormHasItsActualGlobalPrimitive.the_same_original_end_closed_scalar_one_form_has_its_actual_global_primitive K n p₀ a radius aTube hn hReg hTube
  have hReadDerivative : readDerivative g = readForm := by
    funext q
    have hq : q.val ∈ Reg := q.property
    dsimp only [readDerivative, readForm]
    rw [hgDerivative q.val hq]
    rfl
  have hTubeSmooth (s : Circle) : ContDiffOn ℝ ∞ (fun x => g (Φ s x)) (U s) :=
    (hgTube s).1
  have hDerivativeLp : MemLp (readDerivative g) 2 μ := by
    rw [hReadDerivative]
    exact hLp
  have hZero := hWeak g hgRegular hTubeSmooth hDerivativeLp
  rw [hReadDerivative] at hZero
  have hEnergy : Integrable (fun q => ⟪readForm q, readForm q⟫_ℝ) μ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, real_inner_self_eq_norm_sq]
      using hLp.integrable_norm_rpow (by norm_num) (by norm_num)
  have hEnergyNonnegative : 0 ≤ᵐ[μ] (fun q => ⟪readForm q, readForm q⟫_ℝ) :=
    Eventually.of_forall (fun _ => real_inner_self_nonneg)
  have hReadZero : ∀ᵐ q ∂μ, readForm q = 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hEnergyNonnegative hEnergy).mp hZero]
      with q hq
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp hq
  refine ⟨hReadZero, ?_⟩
  have hNu : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  filter_upwards [hReadZero] with q hq
  change readForm q = 0 at hq
  have hFrameRead (i : Fin 3) : a q.val (patchedConeFrame K (n : ℝ) 1 q i) = 0 := by
    have hCoordinate := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) hq
    change a q.val (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : P → S3) q (patchedConeFrame K (n : ℝ) 1 q i)) = 0 at hCoordinate
    have hInclusion :=
      OriginalASDRegularSourcePRO002NativeEndSpatialTangent.same_original_boundary_inclusion_derivative_is_identity K q
    have hFrame :
        mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q
            (patchedConeFrame K (n : ℝ) 1 q i) = patchedConeFrame K (n : ℝ) 1 q i :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
        L (patchedConeFrame K (n : ℝ) 1 q i)) hInclusion
    exact (congrArg (a q.val) hFrame).symm.trans hCoordinate
  ext u
  change a q.val u = 0
  let term := fun i : Fin 3 =>
    patchedConeCoframe K (n : ℝ) 1 q i u • patchedConeFrame K (n : ℝ) 1 q i
  calc
    a q.val u = a q.val (∑ i, term i) :=
      congrArg (a q.val) (patchedConeFrame_expansion K hNu 1 q u).symm
    _ = ∑ i, a q.val (term i) := map_sum (a q.val) _ _
    _ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      let coefficient := patchedConeCoframe K (n : ℝ) 1 q i u
      calc
        a q.val (term i) = coefficient • a q.val (patchedConeFrame K (n : ℝ) 1 q i) :=
          map_smul (a q.val) coefficient (patchedConeFrame K (n : ℝ) 1 q i)
        _ = coefficient • (0 : ℝ) := congrArg (fun x : ℝ => coefficient • x) (hFrameRead i)
        _ = 0 := smul_zero coefficient

end KnotHolonomy.ProofExecution20261113.OriginalClosedAndWeaklyCoclosedEndScalarFormVanishes
