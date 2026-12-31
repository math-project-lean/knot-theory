import KnotHolonomy.ProofExecution20261113.OriginalNativeSphereCurvatureHasItsSamePhysicalEnergy

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open Set Filter Bundle Manifold MeasureTheory
open Module (Basis)
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix InnerProductSpace
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric

namespace KnotHolonomy.ProofExecution20261113.OriginalRoundCurvatureReachesItsActualRescaledEnergyWindows

universe u
def ExpectedWholeB2566 : Prop :=
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q),
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
    letI : BorelSpace S4 := S4RoundVolume.borelSpace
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
      ∀ (c : Bool) (a : E4 → S4)
        (ha : ∀ x, sphereMap c x ∈ (S4LocalTwistedCharts.fundamentalChart E (a x)).baseSet),
      let F := fun (x : E4) (i j : Fin 4) => K (a x) (sphereMap c x) (ha x)
        (nativeTangent c x (basis i)) (nativeTangent c x (basis j))
      (∀ x, physicalSixPair (F x) = energyUp (sphereMap c x) * conformalDensity x) ∧
      Integrable (fun x => physicalSixPair (F x)) (volume : Measure E4) ∧
      (∫ p, energyUp p ∂μ) = (∫ x, physicalSixPair (F x) ∂(volume : Measure E4)) ∧
      ∀ (e : E4 → ℝ) (q : ℕ → E4 → ℝ),
        (e =ᵐ[(volume : Measure E4)] fun x => physicalSixPair (F x)) →
        (∀ n, Integrable (q n) (volume : Measure E4)) →
        (∀ R : ℝ, 0 < R →
          Tendsto (fun n => ∫ x in Metric.closedBall (0 : E4) R, ‖q n x - e x‖)
            atTop (𝓝 0)) →
        Integrable e (volume : Measure E4) ∧
        (∫ p, energyUp p ∂μ) = (∫ x, e x ∂(volume : Measure E4)) ∧
        (0 < ∫ p, energyUp p ∂μ →
          ∃ R : ℝ, 1 < R ∧
            (∫ p, energyUp p ∂μ) / 2 < (∫ x in Metric.closedBall (0 : E4) R, e x) ∧
            ∀ᶠ n in atTop, (∫ p, energyUp p ∂μ) / 2 ≤
              ∫ x in Metric.closedBall (0 : E4) R, q n x)

private theorem sum_fin_four {R : Type*} [AddCommMonoid R] (f : Fin 4 → R) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
  have h1 : (0 : Fin 3).succ = (1 : Fin 4) := by decide
  have h2 : (0 : Fin 2).succ.succ = (2 : Fin 4) := by decide
  have h3 : (0 : Fin 1).succ.succ.succ = (3 : Fin 4) := by decide
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc, h1, h2, h3]

private theorem sum_fin_six {R : Type*} [AddCommMonoid R] (f : Fin 6 → R) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  have h1 : (0 : Fin 5).succ = (1 : Fin 6) := by decide
  have h2 : (0 : Fin 4).succ.succ = (2 : Fin 6) := by decide
  have h3 : (0 : Fin 3).succ.succ.succ = (3 : Fin 6) := by decide
  have h4 : (0 : Fin 2).succ.succ.succ.succ = (4 : Fin 6) := by decide
  have h5 : (0 : Fin 1).succ.succ.succ.succ.succ = (5 : Fin 6) := by decide
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc, h1, h2, h3, h4, h5]

private theorem fiberSquare_neg (M : Matrix (Fin 2) (Fin 2) ℂ) :
    physicalFiberSquare (-M) = physicalFiberSquare M := by
  simp [physicalFiberSquare]

private theorem physicalSixPair_eq_indexedPairs
    (F : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (h31 : F 3 1 = -F 1 3) :
    physicalSixPair F =
      ∑ j : Fin 6, physicalFiberSquare (F (ASDGeometry.pairFirst j) (ASDGeometry.pairSecond j)) := by
  rw [sum_fin_six]
  change physicalSixPair F =
    physicalFiberSquare (F 0 1) + physicalFiberSquare (F 0 2) + physicalFiberSquare (F 0 3) +
      physicalFiberSquare (F 2 3) + physicalFiberSquare (F 3 1) + physicalFiberSquare (F 1 2)
  rw [h31, fiberSquare_neg]
  have h00 : ¬ (0 : Fin 4) < 0 := by decide
  have h01 : (0 : Fin 4) < 1 := by decide
  have h02 : (0 : Fin 4) < 2 := by decide
  have h03 : (0 : Fin 4) < 3 := by decide
  have h10 : ¬ (1 : Fin 4) < 0 := by decide
  have h11 : ¬ (1 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h13 : (1 : Fin 4) < 3 := by decide
  have h20 : ¬ (2 : Fin 4) < 0 := by decide
  have h21 : ¬ (2 : Fin 4) < 1 := by decide
  have h22 : ¬ (2 : Fin 4) < 2 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  have h30 : ¬ (3 : Fin 4) < 0 := by decide
  have h31' : ¬ (3 : Fin 4) < 1 := by decide
  have h32 : ¬ (3 : Fin 4) < 2 := by decide
  have h33 : ¬ (3 : Fin 4) < 3 := by decide
  simp only [physicalSixPair, sum_fin_four, h00, h01, h02, h03, h10, h11, h12, h13,
    h20, h21, h22, h23, h30, h31', h32, h33, ite_true, ite_false, zero_add, add_zero]
  ac_rfl

private theorem bivector_swap {X : Type*} [AddCommGroup X] [Module ℝ X] (v w : X) :
    exteriorPower.ιMulti ℝ 2 ![w,v] = -exteriorPower.ιMulti ℝ 2 ![v,w] := by
  have h : (![v,w] ∘ Equiv.swap (0 : Fin 2) 1) = ![w,v] := by
    funext i
    fin_cases i <;> simp
  exact h ▸ (exteriorPower.ιMulti ℝ 2).map_swap ![v,w] (by decide : (0 : Fin 2) ≠ 1)

private theorem exists_outward_frame_basis (c : Bool) (x : E4) :
    ∃ b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (sphereMap c x)),
      (∀ i, b i = nativeFrame c x i) ∧
      b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (sphereMap c x) ∧
      ∀ i j, roundInner (sphereMap c x) (b i) (b j) = if i = j then 1 else 0 := by
  let scale := (conformalFactor x)⁻¹
  have hscale : 0 < scale := inv_pos.mpr (conformalFactor_positive x)
  let b₀ := S4OutwardNativeOrientation.chartTangentBasis c x
  let units : Fin 4 → ℝˣ := fun _ => Units.mk0 scale hscale.ne'
  let b := b₀.unitsSMul units
  have hb (i : Fin 4) : b i = scale • b₀ i := Module.Basis.unitsSMul_apply (v := b₀) (w := units) i
  have hOrientation : b.orientation = b₀.orientation := by
    symm
    apply (b₀.orientation_eq_iff_det_pos b).2
    change 0 < b₀.det (b₀.unitsSMul units)
    rw [Module.Basis.det_unitsSMul_self]
    change 0 < ∏ _i : Fin 4, scale
    exact Finset.prod_pos fun _ _ => hscale
  have hRead (i : Fin 4) : b i = nativeFrame c x i :=
    (hb i).trans (congrArg (fun v => scale • v) (S4OutwardNativeOrientation.chartTangentBasis_apply c x i))
  have hFrame :=
    @OriginalNativeSphereCurvatureHasItsSamePhysicalEnergy.the_same_two_stereographic_native_frames_read_the_positive_unit_round_volume c x
  refine ⟨b, hRead, hOrientation.trans (S4OutwardNativeOrientation.chart_orientation c x), ?_⟩
  intro i j
  rw [hRead i, hRead j]
  exact hFrame.2 i j

private theorem fixed_window_mass {e : E4 → ℝ} {q : ℕ → E4 → ℝ}
    (he : Integrable e (volume : Measure E4))
    (hq : ∀ n, Integrable (q n) (volume : Measure E4))
    (hLocal : ∀ R : ℝ, 0 < R →
      Tendsto (fun n => ∫ x in Metric.closedBall (0 : E4) R, ‖q n x - e x‖) atTop (𝓝 0))
    (hPos : 0 < ∫ x, e x ∂(volume : Measure E4)) :
    ∃ R : ℝ, 1 < R ∧
      (∫ x, e x ∂(volume : Measure E4)) / 2 < (∫ x in Metric.closedBall (0 : E4) R, e x) ∧
      ∀ᶠ n in atTop, (∫ x, e x ∂(volume : Measure E4)) / 2 ≤
        ∫ x in Metric.closedBall (0 : E4) R, q n x := by
  let B : ℕ → Set E4 := fun m => Metric.closedBall 0 (m : ℝ)
  have hMono : Monotone B := fun _ _ h => Metric.closedBall_subset_closedBall (by exact_mod_cast h)
  have hCover : (⋃ m, B m) = Set.univ := Metric.iUnion_closedBall_nat (0 : E4)
  have hGlobal : Tendsto (fun m => ∫ x in B m, e x) atTop (𝓝 (∫ x, e x)) := by
    have h := tendsto_setIntegral_of_monotone (s := B)
      (fun _ => Metric.isClosed_closedBall.measurableSet) hMono he.integrableOn
    simpa only [hCover, Measure.restrict_univ] using h
  have hHalf : (∫ x, e x) / 2 < ∫ x, e x := by linarith
  have hLarge := (tendsto_order.1 hGlobal).1 _ hHalf
  obtain ⟨m, hm, hMass⟩ := ((eventually_gt_atTop (1 : ℕ)).and hLarge).exists
  have hmReal : (1 : ℝ) < m := by exact_mod_cast hm
  have hWindow : Tendsto (fun n => ∫ x in B m, q n x) atTop (𝓝 (∫ x in B m, e x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hLocal (m : ℝ) (zero_lt_one.trans hmReal)) (fun _ => norm_nonneg _) (fun n => ?_)
    rw [← integral_sub (hq n).restrict he.restrict]
    exact norm_integral_le_integral_norm _
  exact ⟨m, hmReal, hMass, ((tendsto_order.1 hWindow).1 _ hMass).mono fun _ h => h.le⟩

theorem the_same_round_curvature_reaches_its_actual_rescaled_energy_windows :
    ExpectedWholeB2566.{u} := by
  intro E A hA hC μ K energyUp hIntegrable _hNonnegative hSix c a ha F
  have hPoint (x : E4) :
      physicalSixPair (F x) = energyUp (sphereMap c x) * conformalDensity x := by
    obtain ⟨b, hRead, hOrient, hInner⟩ := exists_outward_frame_basis c x
    let Fhat := fun i j : Fin 4 => K (a x) (sphereMap c x) (ha x) (nativeFrame c x i) (nativeFrame c x j)
    have h31 : Fhat 3 1 = -Fhat 1 3 := by
      let L := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC
        (a x) (sphereMap c x) (ha x)
      change L (exteriorPower.ιMulti ℝ 2 ![nativeFrame c x 3,nativeFrame c x 1]) =
        -L (exteriorPower.ιMulti ℝ 2 ![nativeFrame c x 1,nativeFrame c x 3])
      rw [bivector_swap, map_neg]
    have hEnergy : energyUp (sphereMap c x) = physicalSixPair Fhat := by
      rw [physicalSixPair_eq_indexedPairs Fhat h31]
      simpa only [hRead, Fhat] using hSix (a x) (sphereMap c x) (ha x) b ⟨hOrient, hInner⟩
    rw [hEnergy]
    have hScale :=
      @OriginalNativeSphereCurvatureHasItsSamePhysicalEnergy.the_actual_native_bivector_curvature_scales_in_the_same_positive_stereographic_frame.{u}
        E A hA hC c x (a x) (ha x)
    exact hScale.2.symm
  have hTransport :=
    @OriginalNativeSphereCurvatureHasItsSamePhysicalEnergy.the_same_outward_round_density_transports_its_actual_integral_in_both_charts
      energyUp hIntegrable c
  have hF : Integrable (fun x => physicalSixPair (F x)) (volume : Measure E4) :=
    hTransport.1.congr (Eventually.of_forall fun x => (hPoint x).symm)
  have hMass : (∫ p, energyUp p ∂μ) = (∫ x, physicalSixPair (F x) ∂(volume : Measure E4)) :=
    hTransport.2.trans (integral_congr_ae (Eventually.of_forall fun x => (hPoint x).symm))
  refine ⟨hPoint, hF, hMass, ?_⟩
  intro e q hEq hq hLocal
  have he : Integrable e (volume : Measure E4) := hF.congr hEq.symm
  have hMassE : (∫ p, energyUp p ∂μ) = (∫ x, e x ∂(volume : Measure E4)) :=
    hMass.trans (integral_congr_ae hEq.symm)
  refine ⟨he, hMassE, ?_⟩
  rw [hMassE]
  exact fixed_window_mass he hq hLocal

end KnotHolonomy.ProofExecution20261113.OriginalRoundCurvatureReachesItsActualRescaledEnergyWindows
