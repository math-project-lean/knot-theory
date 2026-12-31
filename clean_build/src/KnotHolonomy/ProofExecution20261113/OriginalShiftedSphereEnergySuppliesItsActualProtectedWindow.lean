import KnotHolonomy.ProofExecution20261113.OriginalRoundCurvatureReachesItsActualRescaledEnergyWindows

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open Module (Basis)
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix InnerProductSpace
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalShiftedSphereEnergySuppliesItsActualProtectedWindow

universe u

def ExpectedWholeB2598 : Prop :=
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun q => f q • t q) q v =
          f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q),
    let μ := S4RoundVolume.roundVolume
    let K := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
        (v w : TangentSpace (𝓡 4) p) =>
      S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
        (exteriorPower.ιMulti ℝ 2 ![v,w])
    ∀ (energyUp : S4 → ℝ),
      Integrable energyUp μ →
      (∀ p, 0 ≤ energyUp p) →
      (∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
        (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)),
        (b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p ∧
          ∀ i j, roundInner p (b i) (b j) = if i = j then 1 else 0) →
        energyUp p = ∑ j : Fin 6, physicalFiberSquare
          (K a p hp (b (ASDGeometry.pairFirst j)) (b (ASDGeometry.pairSecond j)))) →
      ∀ (b : E4) (fEnergy : E4 → ℝ) (q : ℕ → E4 → ℝ),
        ((fun x : E4 => energyUp (sphereMap false x) * conformalDensity x) =ᵐ[(volume : Measure E4)]
          fun x => fEnergy (x - b)) →
        Integrable fEnergy (volume : Measure E4) → (∀ x, 0 ≤ fEnergy x) →
        (∀ n, Integrable (q n) (volume : Measure E4)) → (∀ n x, 0 ≤ q n x) →
        (∀ R : ℝ, 0 < R →
          Tendsto (fun n => ∫ x in Metric.closedBall (0 : E4) R, ‖q n x - fEnergy x‖)
            atTop (𝓝 0)) →
        (∫ p, energyUp p ∂μ) = (∫ x, fEnergy x ∂(volume : Measure E4)) ∧
        (0 < ∫ x, fEnergy x ∂(volume : Measure E4) →
          ∃ R : ℝ, 1 < R ∧
            (∫ p, energyUp p ∂μ) / 2 < (∫ x in Metric.closedBall (0 : E4) R, fEnergy x) ∧
            ∀ᶠ n in atTop, (∫ p, energyUp p ∂μ) / 2 ≤
              ∫ x in Metric.closedBall (0 : E4) R, q n x)

end KnotHolonomy.ProofExecution20261113.OriginalShiftedSphereEnergySuppliesItsActualProtectedWindow


set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalShiftedSphereEnergySuppliesItsActualProtectedWindow

universe u

private theorem setIntegral_sub_ball (b : E4) (R : ℝ) (f : E4 → ℝ) :
    (∫ x in Metric.closedBall (0 : E4) R, f (x - b)) =
      ∫ x in Metric.closedBall (-b) R, f x := by
  have hpre : (fun x : E4 => x - b) ⁻¹' Metric.closedBall (-b) R =
      Metric.closedBall (0 : E4) R := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add,
      sub_add_cancel, sub_zero]
  have hpres : MeasurePreserving (fun x : E4 => x - b) (volume : Measure E4) volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure E4) (-b)
  have hemb : MeasurableEmbedding (fun x : E4 => x - b) := by
    simpa only [sub_eq_add_neg] using measurableEmbedding_addRight (-b)
  rw [← hpre]
  exact hpres.setIntegral_preimage_emb hemb f _

private theorem shifted_closedBall_subset (b : E4) (R : ℝ) :
    Metric.closedBall (-b) R ⊆ Metric.closedBall (0 : E4) (R + ‖b‖) := by
  intro x hx
  exact Metric.mem_closedBall.mpr <| calc
    dist x 0 ≤ dist x (-b) + dist (-b) 0 := dist_triangle _ _ _
    _ ≤ R + ‖b‖ := by
      rw [dist_zero_right, norm_neg]
      exact add_le_add (Metric.mem_closedBall.mp hx) le_rfl

private theorem shifted_setIntegral_le (b : E4) (R : ℝ) {f : E4 → ℝ}
    (hf : Integrable f (volume : Measure E4)) (hnonneg : ∀ x, 0 ≤ f x) :
    (∫ x in Metric.closedBall (-b) R, f x) ≤
      ∫ x in Metric.closedBall (0 : E4) (R + ‖b‖), f x :=
  setIntegral_mono_set hf.integrableOn (Eventually.of_forall hnonneg)
    (Eventually.of_forall (fun _ hx => shifted_closedBall_subset b R hx))

theorem the_same_shifted_sphere_energy_supplies_its_actual_protected_window :
    ExpectedWholeB2598.{u} := by
  intro E A hA hC μ K energyUp hUp hUpNonneg hSix b fEnergy q hChart hf hfNonneg hq hqNonneg hLocal
  let a : E4 → S4 := sphereMap false
  have ha (x : E4) : sphereMap false x ∈ (S4LocalTwistedCharts.fundamentalChart E (a x)).baseSet := by
    let _ : FiberBundle ASDSectors.SU2Model E.Fiber := E.fiberBundle
    exact FiberBundle.mem_baseSet_trivializationAt ASDSectors.SU2Model E.Fiber (a x)
  let e : E4 → ℝ := fun x => fEnergy (x - b)
  let q' : ℕ → E4 → ℝ := fun n x => q n (x - b)
  have hq' (n : ℕ) : Integrable (q' n) (volume : Measure E4) := by
    simpa only [q', sub_eq_add_neg] using (hq n).comp_add_right (-b)
  have hLocal' (R : ℝ) (hR : 0 < R) :
      Tendsto (fun n => ∫ x in Metric.closedBall (0 : E4) R, ‖q' n x - e x‖) atTop (𝓝 0) := by
    have hBig := hLocal (R + ‖b‖) (lt_of_lt_of_le hR (le_add_of_nonneg_right (norm_nonneg b)))
    have hSmall :
        Tendsto (fun n => ∫ x in Metric.closedBall (-b) R, ‖q n x - fEnergy x‖) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBig
      · intro n
        exact integral_nonneg (fun _ => norm_nonneg _)
      · intro n
        exact shifted_setIntegral_le b R ((hq n).sub hf).norm (fun _ => norm_nonneg _)
    have hNormIntegral (n : ℕ) :
        (∫ x in Metric.closedBall (0 : E4) R, ‖q' n x - e x‖) =
          ∫ x in Metric.closedBall (-b) R, ‖q n x - fEnergy x‖ :=
      setIntegral_sub_ball b R (fun y => ‖q n y - fEnergy y‖)
    simpa only [hNormIntegral] using hSmall
  have hNative :=
    @OriginalRoundCurvatureReachesItsActualRescaledEnergyWindows.the_same_round_curvature_reaches_its_actual_rescaled_energy_windows
      E A hA hC energyUp hUp hUpNonneg hSix false a ha
  have hMatch (x : E4) := hNative.1 x
  have hProtected := hNative.2.2.2 e q'
    (hChart.symm.trans (Eventually.of_forall (fun x => (hMatch x).symm))) hq' hLocal'
  have hTranslate : (∫ x, e x ∂(volume : Measure E4)) =
      ∫ x, fEnergy x ∂(volume : Measure E4) := by
    simpa only [e, sub_eq_add_neg] using
      (integral_add_right_eq_self (μ := (volume : Measure E4)) fEnergy (-b))
  have hTotal : (∫ p, energyUp p ∂μ) = (∫ x, fEnergy x ∂(volume : Measure E4)) :=
    hProtected.2.1.trans hTranslate
  refine ⟨hTotal, ?_⟩
  intro hPos
  obtain ⟨R, hR, hEnergy, hSeq⟩ := hProtected.2.2 (hTotal ▸ hPos)
  refine ⟨R + ‖b‖, lt_of_lt_of_le hR (le_add_of_nonneg_right (norm_nonneg b)), ?_, ?_⟩
  · exact hEnergy.trans_le ((setIntegral_sub_ball b R fEnergy).trans_le
      (shifted_setIntegral_le b R hf hfNonneg))
  · filter_upwards [hSeq] with n hn
    exact hn.trans ((setIntegral_sub_ball b R (q n)).trans_le
      (shifted_setIntegral_le b R (hq n) (hqNonneg n)))

end KnotHolonomy.ProofExecution20261113.OriginalShiftedSphereEnergySuppliesItsActualProtectedWindow
