import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09NativeNormalFTC
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09NativeTangentFTC
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry GC01 ContinuousAlternatingMap

abbrev ThreeCoefficient := E4 [⋀^Fin 3]→L[ℝ] ℂ
def omitFrameEval (i : Fin 4) : ThreeCoefficient →L[ℝ] ℂ :=
  ContinuousAlternatingMap.apply ℝ E4 ℂ (i.removeNth filledFrame)

theorem omittedCoefficient_deriv (S : Set E4) (A : E4 → ThreeCoefficient)
    (hU : UniqueDiffOn ℝ S) (hA : DifferentiableOn ℝ A S)
    (i : Fin 4) {z : E4} (hz : z ∈ S) :
    fderivWithin ℝ (omitFrameEval i ∘ A) S z =
      (omitFrameEval i).comp (fderivWithin ℝ A S z) :=
  ((omitFrameEval i).hasFDerivAt.comp_hasFDerivWithinAt z
    (hA z hz).hasFDerivWithinAt).fderivWithin (hU z hz)

theorem compact_projection_bound (K : Set E4) (hK : IsCompact K) (i : Fin 4) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ K, |EuclideanSpace.proj i z| < R := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (EuclideanSpace.proj i).continuous.continuousOn
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro z hz
  have h := hC z hz
  rw [Real.norm_eq_abs] at h
  linarith [le_max_left C 0]

theorem halfspace_exterior_stokes (A : E4 → ThreeCoefficient) (K : Set E4)
    (hK : IsCompact K) (hKS : K ⊆ filledHalfspace)
    (hD : UniqueDiffOn ℝ filledHalfspace) (hA : ContDiffOn ℝ ∞ A filledHalfspace)
    (hz : ∀ x ∈ filledHalfspace, x ∉ K → A x = 0) :
    (∫ z in filledHalfspace, extDerivWithin A filledHalfspace z filledFrame) =
      -(∫ y : Fin 3 → ℝ, A (tangentialInsertCLM4 y) boundaryFrame) := by
  let b := fun i : Fin 4 => omitFrameEval i ∘ A
  let g := fun i : Fin 4 => fun z => fderivWithin ℝ (b i) filledHalfspace z (filledFrame i)
  have hb (i : Fin 4) : ContDiffOn ℝ ∞ (b i) filledHalfspace :=
    (omitFrameEval i).contDiff.comp_contDiffOn hA
  have hzb (i : Fin 4) : ∀ x ∈ filledHalfspace, x ∉ K → b i x = 0 := by
    intro z hS hK
    exact (congrArg (omitFrameEval i) (hz z hS hK)).trans (map_zero _)
  have hTerm (i : Fin 4) : IntegrableOn (g i) filledHalfspace volume :=
    withinDirectional_integrable volume filledHalfspace_measurable hK hKS hD (b i) (hb i)
      (hzb i) _
  have hg (i : Fin 3) : (∫ z in filledHalfspace, g i.succ z) = 0 := by
    obtain ⟨R,hR,hbound⟩ := compact_projection_bound K hK i.succ
    exact nativeTangentDirectionalFTC (b i.succ) K hK hKS hD (hb i.succ) (hzb i.succ) i R hR hbound
  have h0 : (∫ z in filledHalfspace, g 0 z) =
      -(∫ y : Fin 3 → ℝ, A (tangentialInsertCLM4 y) boundaryFrame) := by
    obtain ⟨R,hR,hbound⟩ := compact_projection_bound K hK 0
    exact nativeNormalDirectionalFTC (b 0) K hK hKS hD (hb 0) (hzb 0) R hR
      (fun z hz => (le_abs_self _).trans_lt (hbound z hz))
  have he : EqOn (fun z => extDerivWithin A filledHalfspace z filledFrame)
      (fun z => g 0 z + ∑ i : Fin 3, (-1 : ℝ) ^ i.succ.val • g i.succ z) filledHalfspace := by
    intro z hz
    change (alternatizeUncurryFin (fderivWithin ℝ A filledHalfspace z)) filledFrame =
      g 0 z + ∑ i : Fin 3, (-1 : ℝ) ^ i.succ.val • g i.succ z
    rw [derivative_normal_plus_tangential]
    have hG (i : Fin 4) : g i z =
      (fderivWithin ℝ A filledHalfspace z (filledFrame i)) (i.removeNth filledFrame) := by
      change fderivWithin ℝ (omitFrameEval i ∘ A) filledHalfspace z (filledFrame i) = _
      rw [omittedCoefficient_deriv _ _ hD (hA.differentiableOn (by simp)) i hz]
      rfl
    simp only [hG]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    fin_cases j <;> norm_num [pow_succ]
  have hs (i : Fin 3) : IntegrableOn (fun z => (-1 : ℝ) ^ i.succ.val • g i.succ z)
      filledHalfspace volume := by
    change Integrable (((-1 : ℝ) ^ i.succ.val) • g i.succ) (volume.restrict filledHalfspace)
    exact (hTerm i.succ).smul ((-1 : ℝ) ^ i.succ.val)
  have hSum : IntegrableOn (fun z => ∑ i : Fin 3, (-1 : ℝ) ^ i.succ.val • g i.succ z)
      filledHalfspace volume := integrable_finsetSum _ (fun i _ => hs i)
  rw [setIntegral_congr_fun filledHalfspace_measurable he, integral_add (hTerm 0) hSum]
  rw [integral_finsetSum _ (fun i _ => hs i)]
  have hZero : ∀ i : Fin 3, (∫ z in filledHalfspace, (-1 : ℝ) ^ i.succ.val • g i.succ z) = 0 := by
    intro i
    rw [integral_smul, hg i, smul_zero]
  simp only [hZero, Finset.sum_const_zero, add_zero]
  exact h0

#print axioms halfspace_exterior_stokes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
