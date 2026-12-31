import KnotHolonomy.ProofExecution20261113.SpatialContinuousWeakPrimitivesHaveTheirActualConstantDifference
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SpatialWeakPrimitivesKeepTheirActualCenteredIsometries

def ExpectedWholeB2423 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let μ := (volume : Measure E)
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := fun (i : Fin 3) (f : E → ℝ) (x : E) => fderiv ℝ f x (basis i)
  ∀ (O : Set E) (a : E) (r : ℝ), 0 < r → Metric.closedBall a r ⊆ O →
    let ν := μ.restrict O
    let B := Metric.ball a r
    let B₀ := Metric.ball a (r / 2)
    let ν₀ := μ.restrict B₀
    ∀ (u : Lp E 2 ν) (f : E → ℝ), ContinuousOn f B →
      (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
        ∀ i : Fin 3,
          Integrable (fun x => f x * D i φ x) ν ∧
          Integrable (fun x => u x i * φ x) ν ∧
          (∫ x, f x * D i φ x ∂ν) = -(∫ x, u x i * φ x ∂ν)) →
      ∃ f₀ : Lp ℝ 2 ν₀, f =ᵐ[ν₀] ⇑f₀ ∧
        ∀ R : E ≃ₗᵢ[ℝ] E, R a = a →
          (∀ᵐ x ∂ν₀, ∀ v : E,
            (∑ i : Fin 3, u (R x) i * (R v) i) = ∑ i : Fin 3, u x i * v i) →
          ∀ x ∈ B₀, f (R x) = f x


open Function Filter
open SpatialContinuousWeakPrimitivesHaveTheirActualConstantDifference
  (the_spatial_continuous_weak_primitives_have_their_actual_constant_difference)

set_option Elab.async false
set_option maxHeartbeats 2600000

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev basis3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev partialRead (i : Fin 3) (φ : E3 → ℝ) (x : E3) := fderiv ℝ φ x (basis3 i)

private def weakPartials (S : Set E3) (ν : Measure E3) (u : E3 → E3) (f : E3 → ℝ) : Prop :=
  ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
    ∀ i : Fin 3,
      Integrable (fun x => f x * partialRead i φ x) ν ∧
      Integrable (fun x => u x i * φ x) ν ∧
      (∫ x, f x * partialRead i φ x ∂ν) = -(∫ x, u x i * φ x ∂ν)

private theorem integral_restrict_eq_of_zero_off {S : Set E3} (hS : MeasurableSet S)
    (ν : Measure E3) (F : E3 → ℝ) (hF : ∀ x ∉ S, F x = 0) :
    (∫ x, F x ∂ν.restrict S) = ∫ x, F x ∂ν := by
  rw [← integral_indicator hS]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hF x hx]

private theorem restrict_weak_partials {S T : Set E3} (hS : MeasurableSet S) (hST : S ⊆ T)
    {ν : Measure E3} {u : E3 → E3} {f : E3 → ℝ} (h : weakPartials T ν u f) :
    weakPartials S (ν.restrict S) u f := by
  intro φ hφ hφc hφS i
  obtain ⟨hF, hG, hEq⟩ := h φ hφ hφc (hφS.trans hST) i
  refine ⟨hF.mono_measure Measure.restrict_le_self, hG.mono_measure Measure.restrict_le_self, ?_⟩
  have hFzero (x : E3) (hx : x ∉ S) : f x * partialRead i φ x = 0 := by
    have hOutside : x ∉ tsupport φ := fun h => hx (hφS h)
    simp [partialRead, fderiv_of_notMem_tsupport ℝ hOutside]
  have hGzero (x : E3) (hx : x ∉ S) : u x i * φ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφS h)), mul_zero]
  rw [integral_restrict_eq_of_zero_off hS ν _ hFzero, integral_restrict_eq_of_zero_off hS ν _ hGzero]
  exact hEq

private theorem ball_preimage_eq (R : E3 ≃ₗᵢ[ℝ] E3) {a : E3} {ρ : ℝ} (hRa : R a = a) :
    R ⁻¹' Metric.ball a ρ = Metric.ball a ρ := by
  ext x
  change dist (R x) a < ρ ↔ dist x a < ρ
  have hd : dist (R x) a = dist x a :=
    (congrArg (dist (R x)) hRa.symm).trans (R.isometry.dist_eq x a)
  rw [hd]

private theorem ball_measurePreserving (R : E3 ≃ₗᵢ[ℝ] E3) {a : E3} {ρ : ℝ} (hRa : R a = a) :
    MeasurePreserving R ((volume : Measure E3).restrict (Metric.ball a ρ))
      ((volume : Measure E3).restrict (Metric.ball a ρ)) := by
  have h := R.measurePreserving.restrict_preimage
    (s := Metric.ball a ρ) Metric.isOpen_ball.measurableSet
  rw [ball_preimage_eq R hRa] at h
  exact h

private theorem memLp_on_interior_ball {a : E3} {ρ : ℝ} {f : E3 → ℝ}
    (hf : ContinuousOn f (Metric.closedBall a ρ)) :
    MemLp f 2 ((volume : Measure E3).restrict (Metric.ball a ρ)) := by
  let μ := (volume : Measure E3)
  let S := Metric.ball a ρ
  have hS : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have hSub : S ⊆ Metric.closedBall a ρ := Metric.ball_subset_closedBall
  have hK : IsCompact (Metric.closedBall a ρ) := isCompact_closedBall a ρ
  let : IsFiniteMeasure (μ.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hSub).trans_lt hK.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  have hMeas : AEStronglyMeasurable f (μ.restrict S) := (hf.mono hSub).aestronglyMeasurable hS
  apply MemLp.of_bound hMeas M
  filter_upwards [ae_restrict_mem hS] with x hx using hM x (hSub hx)

private def covectorRead (u : E3 → E3) (v x : E3) : ℝ := ∑ j : Fin 3, u x j * v j

private theorem covectorRead_basis (u : E3 → E3) (i : Fin 3) (x : E3) :
    covectorRead u (basis3 i) x = u x i := by
  simp [covectorRead, EuclideanSpace.basisFun_apply]

private theorem directional_weak_pair {S : Set E3} {ν : Measure E3} {u : E3 → E3} {f : E3 → ℝ}
    (hWeak : weakPartials S ν u f) {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφS : tsupport φ ⊆ S) (v : E3) :
    (∫ x, f x * fderiv ℝ φ x v ∂ν) = -(∫ x, covectorRead u v x * φ x ∂ν) := by
  have hv : (∑ j : Fin 3, v j • basis3 j) = v := by
    simpa only [EuclideanSpace.basisFun_repr] using basis3.sum_repr v
  let F (j : Fin 3) (x : E3) := v j * (f x * partialRead j φ x)
  let G (j : Fin 3) (x : E3) := v j * (u x j * φ x)
  have hF (j : Fin 3) : Integrable (F j) ν := ((hWeak φ hφ hφc hφS j).1).const_mul (v j)
  have hG (j : Fin 3) : Integrable (G j) ν := ((hWeak φ hφ hφc hφS j).2.1).const_mul (v j)
  have hEq (j : Fin 3) : (∫ x, F j x ∂ν) = -(∫ x, G j x ∂ν) := by
    simp only [F, G, integral_const_mul, (hWeak φ hφ hφc hφS j).2.2, mul_neg]
  calc
    (∫ x, f x * fderiv ℝ φ x v ∂ν) = ∫ x, ∑ j : Fin 3, F j x ∂ν := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        conv_lhs => rw [← hv]
        simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        exact mul_left_comm _ _ _
    _ = ∑ j : Fin 3, ∫ x, F j x ∂ν := integral_finsetSum _ (fun j _ => hF j)
    _ = -(∫ x, ∑ j : Fin 3, G j x ∂ν) := by
      rw [integral_finsetSum _ (fun j _ => hG j), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => hEq j)
    _ = -(∫ x, covectorRead u v x * φ x ∂ν) := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [covectorRead, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        exact (mul_assoc (v j) (u x j) (φ x)).symm.trans (congrArg (· * φ x) (mul_comm _ _))

private theorem transformed_weak_pairing {a : E3} {ρ : ℝ} {u : E3 → E3} {f : E3 → ℝ}
    (R : E3 ≃ₗᵢ[ℝ] E3) (hRa : R a = a)
    (hWeak : weakPartials (Metric.ball a ρ) ((volume : Measure E3).restrict (Metric.ball a ρ)) u f)
    (hCov : ∀ᵐ x ∂((volume : Measure E3).restrict (Metric.ball a ρ)),
      ∀ v : E3, covectorRead u (R v) (R x) = covectorRead u v x)
    (φ : E3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφS : tsupport φ ⊆ Metric.ball a ρ) (i : Fin 3) :
    (∫ x in Metric.ball a ρ, f (R x) * partialRead i φ x) =
      -(∫ x in Metric.ball a ρ, u x i * φ x) := by
  let S := Metric.ball a ρ
  let ν := (volume : Measure E3).restrict S
  let ψ : E3 → ℝ := φ ∘ R.symm
  let L : E3 →L[ℝ] E3 := R.toContinuousLinearEquiv.toContinuousLinearMap
  let Lsymm : E3 →L[ℝ] E3 := R.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let v := R (basis3 i)
  have hRaSymm : R.symm a = a :=
    (congrArg R.symm hRa.symm).trans (R.symm_apply_apply a)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp Lsymm.contDiff
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph R.symm.toHomeomorph
  have hψS : tsupport ψ ⊆ S := by
    have hPre : tsupport ψ ⊆ R.symm ⁻¹' tsupport φ :=
      closure_minimal (fun _ hx => subset_closure hx) ((isClosed_tsupport φ).preimage R.symm.continuous)
    simpa only [S, ball_preimage_eq R.symm hRaSymm] using hPre.trans (preimage_mono hφS)
  have hψR : ψ ∘ R = φ := by
    funext x
    simp [ψ]
  have hDeriv (x : E3) : fderiv ℝ ψ (R x) v = partialRead i φ x := by
    have hLinear : HasFDerivAt (fun y : E3 => R y) L x := L.hasFDerivAt
    have hChain := (hψ.differentiable (by simp) (R x)).hasFDerivAt.comp x hLinear
    have hChain' : fderiv ℝ (ψ ∘ R) x = (fderiv ℝ ψ (R x)).comp L := hChain.fderiv
    rw [← hψR]
    exact (congrArg (fun A : E3 →L[ℝ] ℝ => A (basis3 i)) hChain').symm
  have hPres : MeasurePreserving R ν ν := ball_measurePreserving R hRa
  have hEmb : MeasurableEmbedding R := R.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  calc
    (∫ x, f (R x) * partialRead i φ x ∂ν) = ∫ x, f (R x) * fderiv ℝ ψ (R x) v ∂ν := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => congrArg (f (R x) * ·) (hDeriv x).symm
    _ = ∫ y, f y * fderiv ℝ ψ y v ∂ν :=
      hPres.integral_comp hEmb (fun y => f y * fderiv ℝ ψ y v)
    _ = -(∫ y, covectorRead u v y * ψ y ∂ν) := directional_weak_pair hWeak hψ hψc hψS v
    _ = -(∫ x, covectorRead u v (R x) * ψ (R x) ∂ν) :=
      congrArg Neg.neg (hPres.integral_comp hEmb (fun y => covectorRead u v y * ψ y)).symm
    _ = -(∫ x, u x i * φ x ∂ν) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hCov] with x hx
      rw [show ψ (R x) = φ x from congrFun hψR x, hx (basis3 i), covectorRead_basis]

/-- An actual continuous weak primitive is fixed by each centered isometry preserving its covector. -/
theorem the_spatial_weak_primitives_keep_their_actual_centered_isometries : ExpectedWholeB2423 := by
  intro O a r hr hClosedInside ν B B₀ ν₀ u f hf hWeak
  have hBuffer : Metric.closedBall a (r / 2) ⊆ B := by
    intro x hx
    exact (Metric.mem_closedBall.mp hx).trans_lt (half_lt_self hr)
  have hB₀B : B₀ ⊆ B := (show B₀ ⊆ Metric.closedBall a (r / 2) from
    Metric.ball_subset_closedBall).trans hBuffer
  have hB₀O : B₀ ⊆ O := hB₀B.trans (Metric.ball_subset_closedBall.trans hClosedInside)
  have hSmallWeak : weakPartials B₀ ν₀ (⇑u) f := by
    have h := restrict_weak_partials (S := B₀) Metric.isOpen_ball.measurableSet hB₀B hWeak
    have hν : ν.restrict B₀ = ν₀ := Measure.restrict_restrict_of_subset hB₀O
    rwa [hν] at h
  have hMem : MemLp f 2 ν₀ := memLp_on_interior_ball (hf.mono hBuffer)
  let f₀ := hMem.toLp f
  have hf₀ : f =ᵐ[ν₀] ⇑f₀ := hMem.coeFn_toLp.symm
  refine ⟨f₀, hf₀, ?_⟩
  intro R hRa hCov
  let g : E3 → ℝ := f ∘ R
  have hRpre : R ⁻¹' B₀ = B₀ := ball_preimage_eq R hRa
  have hg : ContinuousOn g B₀ := (hf.mono hB₀B).comp R.continuous.continuousOn (fun x hx => by
    change x ∈ R ⁻¹' B₀
    rwa [hRpre])
  have hPres : MeasurePreserving R ν₀ ν₀ := ball_measurePreserving R hRa
  have hgMem : MemLp g 2 ν₀ := hMem.comp_measurePreserving hPres
  let g₀ := hgMem.toLp g
  have hg₀ : g =ᵐ[ν₀] ⇑g₀ := hgMem.coeFn_toLp.symm
  have hCompact : IsCompact (closure B₀) :=
    (isCompact_closedBall a (r / 2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hConnected : IsPreconnected B₀ := (convex_ball a (r / 2)).isPreconnected
  obtain ⟨c, hc⟩ := (the_spatial_continuous_weak_primitives_have_their_actual_constant_difference
    B₀ Metric.isOpen_ball hConnected hCompact).2 f₀ g₀ f g (hf.mono hB₀B) hg hf₀ hg₀ (by
      intro φ hφ hφc hφS i
      calc
        (∫ x, f₀ x * partialRead i φ x ∂ν₀) = ∫ x, f x * partialRead i φ x ∂ν₀ :=
          integral_congr_ae (hf₀.symm.mono fun x hx => congrArg (· * partialRead i φ x) hx)
        _ = -(∫ x, u x i * φ x ∂ν₀) := (hSmallWeak φ hφ hφc hφS i).2.2
        _ = ∫ x, g x * partialRead i φ x ∂ν₀ :=
          (transformed_weak_pairing R hRa hSmallWeak hCov φ hφ hφc hφS i).symm
        _ = ∫ x, g₀ x * partialRead i φ x ∂ν₀ :=
          integral_congr_ae (hg₀.mono fun x hx => congrArg (· * partialRead i φ x) hx))
  have ha : a ∈ B₀ := Metric.mem_ball_self (half_pos hr)
  have hc0 : c = 0 := (hc a ha).symm.trans (by simp [g, hRa])
  exact fun x hx => (sub_eq_zero.mp ((hc x hx).trans hc0)).symm

end KnotHolonomy.ProofExecution20261113.SpatialWeakPrimitivesKeepTheirActualCenteredIsometries
