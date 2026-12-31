import KnotHolonomy.ProofExecution20261018.Task0302ActualTenClockChart
import KnotHolonomy.ProofExecution20261018.Task0302ActualTenHorizontalHomotopy

/-! Actual south-puncture point chart and a puncture-preserving homotopy in the
original ordered FIRST/SECOND clocks. No relative-H2 or degree conclusion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualTenNorthChart
open DifferentialGeometry.Topology
open KnotHolonomy.Geometry KnotHolonomy.Family KnotHolonomy.Handoff20261011
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertGlobalPortSources DoubleTwistSeifertGlobalBridgeCut
open DoubleTwistSeifertCircles DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertPositivePortMotion DoubleTwistSeifertBandLocalGeometry
open DoubleTwistSeifertPositiveBandPreparation BowlConnector StemRemoval OffDiagonalTenShear

private theorem south_inner (D : TargetLinkingGaussMap.E3) :
    inner ℝ ((-standardNorthPoleZ : TargetLinkingGaussMap.Sphere2) : TargetLinkingGaussMap.E3) D = -D 2 := by
  change inner ℝ (-(EuclideanSpace.basisFun (Fin 3) ℝ 2)) D = -D 2
  rw [inner_neg_left, EuclideanSpace.basisFun_inner]

private theorem projection_coordinate (D : TargetLinkingGaussMap.E3) (i : Fin 2) :
    ((NorthEquatorPlaneZ.orthogonalProjectionOnto D : NorthEquatorPlaneZ) :
      TargetLinkingGaussMap.E3) i.castSucc = D i.castSucc := by
  have h := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
    (K := NorthEquatorPlaneZ) (northEquatorVectorZ i) D
  change inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)
      ((NorthEquatorPlaneZ.orthogonalProjectionOnto D : NorthEquatorPlaneZ) : TargetLinkingGaussMap.E3) =
    inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc) D at h
  simpa only [EuclideanSpace.basisFun_inner] using h

private theorem projection_decomposition (D : TargetLinkingGaussMap.E3) :
    NorthEquatorPlaneZ.orthogonalProjectionOnto D =
      D 0 • northEquatorVectorZ 0 + D 1 • northEquatorVectorZ 1 := by
  have h0 := projection_coordinate D (0 : Fin 2)
  have h1 := projection_coordinate D (1 : Fin 2)
  change ((NorthEquatorPlaneZ.orthogonalProjectionOnto D : NorthEquatorPlaneZ) :
    TargetLinkingGaussMap.E3) 0 = D 0 at h0
  change ((NorthEquatorPlaneZ.orthogonalProjectionOnto D : NorthEquatorPlaneZ) :
    TargetLinkingGaussMap.E3) 1 = D 1 at h1
  have h := northEquatorVectorZ_decomposition (NorthEquatorPlaneZ.orthogonalProjectionOnto D)
  rw [h0, h1] at h
  exact h

private theorem plane_coordinates (x : NorthEquatorPlaneZ) (i : Fin 2) :
    ((x : TargetLinkingGaussMap.E3) i.castSucc) = 0 →
    inner ℝ (northEquatorVectorZ i) x = 0 := by
  intro hx
  change inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)
    (x : TargetLinkingGaussMap.E3) = 0
  rw [EuclideanSpace.basisFun_inner, hx]

private def quotientClocks : C(ℝ × ℝ, TargetLinkingGaussMap.Torus) where
  toFun q := ((q.1 : TargetLinkingGaussMap.LoopCircle), (q.2 : TargetLinkingGaussMap.LoopCircle))
  continuous_toFun := by
    have hc : Continuous (fun x : ℝ => (x : TargetLinkingGaussMap.LoopCircle)) :=
      AddCircle.continuous_mk' (1 : ℝ)
    exact (hc.comp continuous_fst).prodMk (hc.comp continuous_snd)

private def clockDifference (m : ℕ) (hm : 0 < m) (ε : ℝ) : C(ℝ × ℝ, TargetLinkingGaussMap.E3) :=
  (offDiagonalTenDifference m hm ε).comp
    ((ContinuousMap.const (ℝ × ℝ) (1 : unitInterval)).prodMk quotientClocks)

private def clockGauss (m : ℕ) (hm : 0 < m) (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1) :
    C(ℝ × ℝ, TargetLinkingGaussMap.Sphere2) :=
  (offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval)).comp quotientClocks

private theorem clockGauss_coe (m : ℕ) (hm : 0 < m) (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1) (q : ℝ × ℝ) :
    (clockGauss m hm ε hε hεle q : TargetLinkingGaussMap.E3) =
      ‖clockDifference m hm ε q‖⁻¹ • clockDifference m hm ε q := rfl

private theorem north_inner (D : TargetLinkingGaussMap.E3) :
    inner ℝ (standardNorthPoleZ : TargetLinkingGaussMap.E3) D = D 2 := by
  change inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ 2) D = D 2
  rw [EuclideanSpace.basisFun_inner]

private theorem continuous_height (m : ℕ) (hm : 0 < m) (ε : ℝ) :
    Continuous (fun q : ℝ × ℝ => clockDifference m hm ε q 2) := by
  have hc : Continuous (fun _ : ℝ × ℝ => (standardNorthPoleZ : TargetLinkingGaussMap.E3)) := continuous_const
  have h : Continuous (fun q : ℝ × ℝ => inner ℝ
      (standardNorthPoleZ : TargetLinkingGaussMap.E3) (clockDifference m hm ε q)) :=
    Continuous.inner (𝕜 := ℝ) hc (clockDifference m hm ε).continuous
  exact h.congr (fun q => north_inner (clockDifference m hm ε q))

private theorem normalized_chart (D : TargetLinkingGaussMap.E3)
    (x : TargetLinkingGaussMap.Sphere2)
    (hx : (x : TargetLinkingGaussMap.E3) = ‖D‖⁻¹ • D) (hz : 0 < D 2) :
    ∃ hs : x ∈ SouthComplementZ,
      spherePunctureHomeomorph (-standardNorthPoleZ) ⟨x, hs⟩ =
        (2 / (‖D‖ + D 2)) • NorthEquatorPlaneZ.orthogonalProjectionOnto D := by
  have hD : D ≠ 0 := by intro he; rw [he] at hz; exact (lt_irrefl 0) hz
  have hn : 0 < ‖D‖ := norm_pos_iff.mpr hD
  have hi : 0 < ‖D‖⁻¹ := inv_pos.mpr hn
  have hx2 : (x : TargetLinkingGaussMap.E3) 2 = ‖D‖⁻¹ * D 2 := by
    rw [hx]
    rfl
  have hs : x ∈ SouthComplementZ := by
    change x ≠ -standardNorthPoleZ
    intro he
    have he2 := congrArg (fun z : TargetLinkingGaussMap.Sphere2 =>
      (z : TargetLinkingGaussMap.E3) 2) he
    have hp : ((-standardNorthPoleZ : TargetLinkingGaussMap.Sphere2) :
        TargetLinkingGaussMap.E3) 2 = -1 := by
      change -((EuclideanSpace.basisFun (Fin 3) ℝ 2) 2) = -1
      norm_num [EuclideanSpace.basisFun_apply]
    rw [hp, hx2] at he2
    have hpos := mul_pos hi hz
    linarith
  refine ⟨hs, ?_⟩
  rw [spherePunctureHomeomorph_apply, stereographic_apply, south_inner, hx2]
  have hp : NorthEquatorPlaneZ.orthogonalProjectionOnto
      (x : TargetLinkingGaussMap.E3) =
        ‖D‖⁻¹ • NorthEquatorPlaneZ.orthogonalProjectionOnto D := by
    rw [hx, map_smul]
  rw [hp, smul_smul]
  congr 1
  have hden : 0 < 1 + ‖D‖⁻¹ * D 2 := by positivity
  have hden' : 0 < ‖D‖ + D 2 := by positivity
  change 2 / (1 - -(‖D‖⁻¹ * D 2)) * ‖D‖⁻¹ = 2 / (‖D‖ + D 2)
  rw [sub_neg_eq_add]
  field_simp [ne_of_gt hn, ne_of_gt hden, ne_of_gt hden'] <;> ring

private theorem plane_pair_zero (a b : ℝ) :
    a • northEquatorVectorZ 0 + b • northEquatorVectorZ 1 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun x : NorthEquatorPlaneZ => (x : TargetLinkingGaussMap.E3) 0) h
    have h1 := congrArg (fun x : NorthEquatorPlaneZ => (x : TargetLinkingGaussMap.E3) 1) h
    change a * (EuclideanSpace.basisFun (Fin 3) ℝ 0) 0 +
      b * (EuclideanSpace.basisFun (Fin 3) ℝ 1) 0 = 0 at h0
    change a * (EuclideanSpace.basisFun (Fin 3) ℝ 0) 1 +
      b * (EuclideanSpace.basisFun (Fin 3) ℝ 1) 1 = 0 at h1
    norm_num [EuclideanSpace.basisFun_apply] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    simp only [zero_smul, zero_add]

private theorem scalar_blend_sign (a b τ : ℝ) (hab : 0 < a * b)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : 0 < b * ((1 - τ) * a + τ * b) := by
  have hb : b ≠ 0 := by intro he; rw [he, mul_zero] at hab; exact (lt_irrefl 0) hab
  have hb2 : 0 < b * b := mul_self_pos.mpr hb
  by_cases ht : τ < 1
  · have h1 := mul_pos (by linarith : 0 < 1 - τ) hab
    have h2 := mul_nonneg hτ.1 hb2.le
    calc
      b * ((1 - τ) * a + τ * b) = (1 - τ) * (a * b) + τ * (b * b) := by ring
      _ > 0 := add_pos_of_pos_of_nonneg h1 h2
  · have ht1 : τ = 1 := le_antisymm hτ.2 (le_of_not_gt ht)
    simpa only [ht1, sub_self, zero_mul, one_mul, zero_add] using hb2

variable (m : ℕ) (hm : 0 < m)

private theorem actual_clock_difference (ε : ℝ)
    (S V : ℝ ≃ₜ ℝ)
    (hS : ∀ y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2),
      ∃ s : unitInterval, (s : ℝ) = S y ∧ boundaryCoreLoop m hm 0 s = bowlInclusion m hm
        (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
          (portSource m hm 2 y)))
    (hV : ∀ r ∈ Icc (rootRadius m hm / 2) (rootRadius m hm),
      ∃ u v : unitInterval, (u : ℝ) = r /
        (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) ∧
        (v : ℝ) = V r ∧ boundaryCoreLoop m hm 1 v = physicalCorePath m hm 1 u)
    (q : ℝ × ℝ)
    (hy : S.symm q.1 ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2))
    (hr : V.symm q.2 ∈ Icc (rootRadius m hm / 2) (rootRadius m hm)) :
    ∃ u : unitInterval,
      (u : ℝ) = V.symm q.2 / (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) ∧
      clockDifference m hm ε q = TargetLinkingGaussMap.r3ToE3
        (portTwoShearRemoval m hm 1 (physicalCorePath m hm 1 u : DoubleTwistSeifertPositiveBandSurface.Space) -
          KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
            (bowlInclusion m hm (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
              (portSource m hm 2 (S.symm q.1))))) := by
  obtain ⟨s, hs, hA⟩ := hS (S.symm q.1) hy
  obtain ⟨u, v, hu, hv, hB⟩ := hV (V.symm q.2) hr
  have hs' : (s : ℝ) = q.1 := hs.trans (S.apply_symm_apply q.1)
  have hv' : (v : ℝ) = q.2 := hv.trans (V.apply_symm_apply q.2)
  refine ⟨u, hu, ?_⟩
  change TargetLinkingGaussMap.r3ToE3
      (portTwoShearRemoval m hm 1
        (TargetLinkingGaussMap.closedLoopMap (boundaryCoreLoop m hm 1)
          (q.2 : TargetLinkingGaussMap.LoopCircle) : DoubleTwistSeifertPositiveBandSurface.Space)) -
      TargetLinkingGaussMap.r3ToE3
        (KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
          (TargetLinkingGaussMap.closedLoopMap (boundaryCoreLoop m hm 0)
            (q.1 : TargetLinkingGaussMap.LoopCircle))) = _
  have hAs : TargetLinkingGaussMap.closedLoopMap (boundaryCoreLoop m hm 0)
      ((s : ℝ) : TargetLinkingGaussMap.LoopCircle) = bowlInclusion m hm
        (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
          (portSource m hm 2 (S.symm q.1))) :=
    (TargetLinkingGaussMap.closedLoopMap_apply (boundaryCoreLoop m hm 0) s).trans hA
  have hAq : TargetLinkingGaussMap.closedLoopMap (boundaryCoreLoop m hm 0)
      (q.1 : TargetLinkingGaussMap.LoopCircle) = bowlInclusion m hm
        (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
          (portSource m hm 2 (S.symm q.1))) :=
    (congrArg (fun x : ℝ => TargetLinkingGaussMap.closedLoopMap (boundaryCoreLoop m hm 0)
      (x : TargetLinkingGaussMap.LoopCircle)) hs').symm.trans hAs
  have hBs : TargetLinkingGaussMap.closedLoopMap (boundaryCoreLoop m hm 1)
      ((v : ℝ) : TargetLinkingGaussMap.LoopCircle) = physicalCorePath m hm 1 u :=
    (TargetLinkingGaussMap.closedLoopMap_apply (boundaryCoreLoop m hm 1) v).trans hB
  have hBq : TargetLinkingGaussMap.closedLoopMap (boundaryCoreLoop m hm 1)
      (q.2 : TargetLinkingGaussMap.LoopCircle) = physicalCorePath m hm 1 u :=
    (congrArg (fun x : ℝ => TargetLinkingGaussMap.closedLoopMap (boundaryCoreLoop m hm 1)
      (x : TargetLinkingGaussMap.LoopCircle)) hv').symm.trans hBs
  rw [hAq, hBq, map_sub]
/-- The actual south-puncture chart has its original positive stereographic scale on an internally produced clock neighborhood. -/
theorem exists_actual_north_chart_scaling :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (ε : ℝ)
      (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1), ε < δ →
      let Q := fun q : ℝ × ℝ => ((q.1 : TargetLinkingGaussMap.LoopCircle),
        (q.2 : TargetLinkingGaussMap.LoopCircle))
      let D := fun q : ℝ × ℝ => offDiagonalTenDifference m hm ε ((1 : unitInterval), Q q)
      let G := fun q : ℝ × ℝ => offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval) (Q q)
      ∃ S V : ℝ ≃ₜ ℝ,
        (∀ y : ℝ, S y = (3 + (portClock m hm 3 0 - portClock m hm 2 y) /
          (portClock m hm 3 0 - portClock m hm 1 0)) / 4) ∧
        (∀ r : ℝ, V r = (r / (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) + 2) / 4) ∧
        ∃ rstar : ℝ, rstar ∈ Ioo (rootRadius m hm / 2) (rootRadius m hm) ∧
          rstar * Real.cos (-(Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff
            (rootRadius m hm) (rstar^2)) = ε ∧
          G (S 0, V rstar) = standardNorthPoleZ ∧
          ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (S 0, V rstar) ∈ U ∧
            U ⊆ Ioo ((3 : ℝ) / 4) 1 ×ˢ Ioo ((1 : ℝ) / 2) ((3 : ℝ) / 4) ∧
            (∀ q ∈ U, S.symm q.1 ∈ Ioo (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) ∧
              V.symm q.2 ∈ Ioo (rootRadius m hm / 2) (rootRadius m hm) ∧ 0 < D q 2) ∧
            ∃ hSouth : ∀ q : U, G q ∈ SouthComplementZ,
              ∃ α : C(U, ℝ),
                (∀ q : U, α q = 2 / (‖D q‖ + D q 2)) ∧
                (∀ q : U, 0 < α q) ∧
                ∃ F : C(U, NorthEquatorPlaneZ),
                  (∀ q : U, F q = spherePunctureHomeomorph (-standardNorthPoleZ)
                    ⟨G q, hSouth q⟩) ∧
                  ∀ q : U, F q = α q • NorthEquatorPlaneZ.orthogonalProjectionOnto (D q) := by
  refine ⟨rootRadius m hm, rootRadius_pos m hm, ?_⟩
  intro ε hε hεle hsmall
  obtain ⟨S, hSf, hSi, hSa, hSc⟩ := ActualTenClockChart.exists_actual_first_clock_homeomorph m hm
  obtain ⟨V, hVf, hVi, hVm, hρΔ, hVc, hroot⟩ :=
    ActualTenClockChart.exists_actual_second_clock_homeomorph m hm
  obtain ⟨rstar, hrstar, hfroot, hrect, hnorth⟩ := hroot ε hε hεle ⟨hε.1, hsmall⟩
  have hN : clockGauss m hm ε hε hεle (S 0, V rstar) = standardNorthPoleZ := by
    apply Subtype.ext
    change (offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval)
      (((S 0 : ℝ) : TargetLinkingGaussMap.LoopCircle),
        ((V rstar : ℝ) : TargetLinkingGaussMap.LoopCircle)) : TargetLinkingGaussMap.E3) = _
    rw [hSf 0]
    calc
      _ = WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) := hnorth
      _ = (standardNorthPoleZ : TargetLinkingGaussMap.E3) := by
        ext i
        fin_cases i <;> simp [standardNorthPoleZ, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hcenter : 0 < clockDifference m hm ε (S 0, V rstar) 2 := by
    have hpole2 : (standardNorthPoleZ : TargetLinkingGaussMap.E3) 2 = 1 := by
      simp [standardNorthPoleZ, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    have h := congrArg (fun x : TargetLinkingGaussMap.Sphere2 =>
      (x : TargetLinkingGaussMap.E3) 2) hN
    rw [clockGauss_coe, PiLp.smul_apply, smul_eq_mul, hpole2] at h
    by_contra hn
    have hz : clockDifference m hm ε (S 0, V rstar) 2 ≤ 0 := le_of_not_gt hn
    have hc := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg (clockDifference m hm ε (S 0, V rstar)))) hz
    linarith
  let U : Set (ℝ × ℝ) :=
    {q | S.symm q.1 ∈ Ioo (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) ∧
      V.symm q.2 ∈ Ioo (rootRadius m hm / 2) (rootRadius m hm) ∧ 0 < clockDifference m hm ε q 2}
  have hU : IsOpen U := by
    have hpre : IsOpen ((fun q : ℝ × ℝ => (S.symm q.1, V.symm q.2)) ⁻¹' (Ioo (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) ×ˢ Ioo (rootRadius m hm / 2) (rootRadius m hm))) := (isOpen_Ioo.prod isOpen_Ioo).preimage
      ((S.symm.continuous.comp continuous_fst).prodMk (V.symm.continuous.comp continuous_snd))
    have he : U = ((fun q : ℝ × ℝ => (S.symm q.1, V.symm q.2)) ⁻¹'
        (Ioo (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) ×ˢ
          Ioo (rootRadius m hm / 2) (rootRadius m hm))) ∩
        {q | 0 < clockDifference m hm ε q 2} := by
      ext q
      change (_ ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ _)
      exact and_assoc.symm
    rw [he]
    exact hpre.inter (isOpen_lt continuous_const (continuous_height m hm ε))
  have ha : (S 0, V rstar) ∈ U := by
    change S.symm (S 0) ∈ _ ∧ V.symm (V rstar) ∈ _ ∧ _
    rw [S.symm_apply_apply, V.symm_apply_apply]
    exact ⟨hrect.1, hrstar, hcenter⟩
  have hwin : U ⊆ Ioo ((3 : ℝ) / 4) 1 ×ˢ Ioo ((1 : ℝ) / 2) ((3 : ℝ) / 4) := by
    intro q hq
    have hfirst := (hSc (S.symm q.1) ⟨hq.1.1.le, hq.1.2.le⟩).1
    rw [S.apply_symm_apply] at hfirst
    obtain ⟨u, v, hu, hv, huo, hvo, huv, hΔu, hact, hθ, hc, hB, hclosed⟩ :=
      hVc (V.symm q.2) ⟨hq.2.1.1.le, hq.2.1.2.le⟩
    have hv' : (v : ℝ) = q.2 := hv.trans (V.apply_symm_apply q.2)
    exact ⟨hfirst, hv' ▸ hvo⟩
  let hSouth : ∀ q : U, clockGauss m hm ε hε hεle q ∈ SouthComplementZ := fun q =>
    (normalized_chart (clockDifference m hm ε q) (clockGauss m hm ε hε hεle q)
      (clockGauss_coe m hm ε hε hεle q) q.property.2.2).choose
  have hden : Continuous (fun q : U => ‖clockDifference m hm ε q‖ + clockDifference m hm ε q 2) :=
    (((clockDifference m hm ε).continuous.comp continuous_subtype_val).norm.add
      ((continuous_height m hm ε).comp continuous_subtype_val))
  have hdenpos (q : U) : 0 < ‖clockDifference m hm ε q‖ + clockDifference m hm ε q 2 :=
    add_pos_of_nonneg_of_pos (norm_nonneg _) q.property.2.2
  let α : C(U, ℝ) := ⟨fun q => 2 / (‖clockDifference m hm ε q‖ + clockDifference m hm ε q 2),
    continuous_const.div hden (fun q => ne_of_gt (hdenpos q))⟩
  let gSouth : C(U, SouthComplementZ) := {
    toFun q := ⟨clockGauss m hm ε hε hεle q, hSouth q⟩
    continuous_toFun := ((clockGauss m hm ε hε hεle).continuous.comp continuous_subtype_val).subtype_mk _ }
  let F : C(U, NorthEquatorPlaneZ) := {
    toFun q := spherePunctureHomeomorph (-standardNorthPoleZ) (gSouth q)
    continuous_toFun := (spherePunctureHomeomorph (-standardNorthPoleZ)).continuous.comp gSouth.continuous }
  refine ⟨S, V, hSf, hVf, rstar, hrstar, hfroot, hN, U, hU, ha, hwin,
    (fun q hq => hq), hSouth, α, (fun _ => rfl), ?_, F, (fun _ => rfl), ?_⟩
  · intro q
    exact div_pos (by norm_num) (hdenpos q)
  · intro q
    exact (normalized_chart (clockDifference m hm ε q) (clockGauss m hm ε hε hεle q)
      (clockGauss_coe m hm ε hε hεle q) q.property.2.2).choose_spec
private theorem inverse_first_sign (S : ℝ ≃ₜ ℝ) (hS : StrictAnti (fun x : ℝ => S x))
    (s : ℝ) (hy : S.symm s ≠ 0) : 0 < (-S.symm s) * (s - S 0) := by
  rcases lt_or_gt_of_ne hy with h | h
  · have hs : S 0 < s := by simpa only [S.apply_symm_apply] using hS h
    exact mul_pos (neg_pos.mpr h) (sub_pos.mpr hs)
  · have hs : s < S 0 := by simpa only [S.apply_symm_apply] using hS h
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos h) (sub_neg.mpr hs)

private theorem inverse_second_sign (V : ℝ ≃ₜ ℝ) (hV : StrictMono (fun x : ℝ => V x))
    (v rstar : ℝ) (hr : V.symm v ≠ rstar) : 0 < (V.symm v - rstar) * (v - V rstar) := by
  rcases lt_or_gt_of_ne hr with h | h
  · have hv : v < V rstar := by simpa only [V.apply_symm_apply] using hV h
    exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr hv)
  · have hv : V rstar < v := by simpa only [V.apply_symm_apply] using hV h
    exact mul_pos (sub_pos.mpr h) (sub_pos.mpr hv)

private theorem weighted_sign (b a c α τ : ℝ) (ha : 0 < b * a) (hc : 0 < b * c)
    (hα : 0 < α) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    0 < b * ((1 - τ) * α * a + τ * c) := by
  by_cases ht : τ < 1
  · have h1 : 0 < (1 - τ) * α * (b * a) := mul_pos (mul_pos (by linarith) hα) ha
    have h2 : 0 ≤ τ * (b * c) := mul_nonneg hτ.1 hc.le
    calc
      b * ((1 - τ) * α * a + τ * c) = (1 - τ) * α * (b * a) + τ * (b * c) := by ring
      _ > 0 := add_pos_of_pos_of_nonneg h1 h2
  · have ht1 : τ = 1 := le_antisymm hτ.2 (le_of_not_gt ht)
    simpa only [ht1, sub_self, zero_mul, one_mul, zero_add] using hc

/-- The original point chart is homotopic, in the original ordered clocks, to the literal swap, with precisely its original center as zero at every time. -/
theorem exists_actual_ordered_clock_puncture_homotopy :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (ε : ℝ)
      (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1), ε < δ →
      let Q := fun q : ℝ × ℝ => ((q.1 : TargetLinkingGaussMap.LoopCircle),
        (q.2 : TargetLinkingGaussMap.LoopCircle))
      let D := fun q : ℝ × ℝ => offDiagonalTenDifference m hm ε ((1 : unitInterval), Q q)
      let G := fun q : ℝ × ℝ => offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval) (Q q)
      ∃ S V : ℝ ≃ₜ ℝ,
        (∀ y : ℝ, S y = (3 + (portClock m hm 3 0 - portClock m hm 2 y) /
          (portClock m hm 3 0 - portClock m hm 1 0)) / 4) ∧
        (∀ r : ℝ, V r = (r / (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) + 2) / 4) ∧
        ∃ rstar : ℝ, rstar ∈ Ioo (rootRadius m hm / 2) (rootRadius m hm) ∧
          rstar * Real.cos (-(Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff
            (rootRadius m hm) (rstar^2)) = ε ∧
          G (S 0, V rstar) = standardNorthPoleZ ∧
          ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (S 0, V rstar) ∈ U ∧
            U ⊆ Ioo ((3 : ℝ) / 4) 1 ×ˢ Ioo ((1 : ℝ) / 2) ((3 : ℝ) / 4) ∧
            ∃ hSouth : ∀ q : U, G q ∈ SouthComplementZ,
              ∃ F₀ Fswap : C(U, NorthEquatorPlaneZ),
                (∀ q : U, F₀ q = spherePunctureHomeomorph (-standardNorthPoleZ)
                  ⟨G q, hSouth q⟩) ∧
                (∀ q : U, Fswap q = (q.val.2 - V rstar) • northEquatorVectorZ 0 +
                  (q.val.1 - S 0) • northEquatorVectorZ 1) ∧
                ∃ K : F₀.Homotopy Fswap,
                  ∀ (τ : unitInterval) (q : U), K (τ, q) = 0 ↔ q.val = (S 0, V rstar) := by
  obtain ⟨δC, hδC, hC⟩ := exists_actual_north_chart_scaling m hm
  obtain ⟨δH, hδH, hH⟩ := ActualTenHorizontalHomotopy.exists_actual_horizontal_homotopy m hm
  obtain ⟨δS, hδS, hSign⟩ := ActualTenHorizontalHomotopy.exists_actual_scalar_signs m hm
  refine ⟨min δC (min δH δS), lt_min hδC (lt_min hδH hδS), ?_⟩
  intro ε hε hεle hsmall
  have heC : ε < δC := lt_of_lt_of_le hsmall (min_le_left _ _)
  have heH : ε ∈ Ioo 0 δH := ⟨hε.1,
    lt_of_lt_of_le hsmall (le_trans (min_le_right _ _) (min_le_left _ _))⟩
  have heS : ε ∈ Ioo 0 δS := ⟨hε.1,
    lt_of_lt_of_le hsmall (le_trans (min_le_right _ _) (min_le_right _ _))⟩
  obtain ⟨S, V, hSf, hVf, rstar, hrstar, hfroot, hnorth, U, hU, ha, hwin, hcoords,
    hSouth, α, hαf, hαpos, F₀, hF₀, hFscale⟩ := hC ε hε hεle heC
  change ∀ q : U, F₀ q = α q • NorthEquatorPlaneZ.orthogonalProjectionOnto
    (clockDifference m hm ε q) at hFscale
  obtain ⟨S', hS'f, hS'i, hSa, hSc⟩ := ActualTenClockChart.exists_actual_first_clock_homeomorph m hm
  have hSeq : S' = S := by ext y; rw [hS'f, hSf]
  subst S'
  obtain ⟨V', hV'f, hV'i, hVm, hρΔ, hVc, hVr⟩ :=
    ActualTenClockChart.exists_actual_second_clock_homeomorph m hm
  have hVeq : V' = V := by ext r; rw [hV'f, hVf]
  subst V'
  let ρ := rootRadius m hm
  let Δ := lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth
  let f := fun r : ℝ => r * Real.cos (-(Real.pi / 2) *
    DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2))
  let p := fun y : ℝ => KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
    (bowlInclusion m hm (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
      (portSource m hm 2 y)))
  let c := fun u : unitInterval => portTwoShearRemoval m hm 1
    (physicalCorePath m hm 1 u : DoubleTwistSeifertPositiveBandSurface.Space)
  let h := fun y : ℝ => y - ε * deriv (endClock m hm 2) y /
    Real.sqrt (1 + (deriv (endClock m hm 2) y)^2)
  have hΔ : 0 < Δ := (rootRadius_pos m hm).trans hρΔ
  change f rstar = ε at hfroot
  have heρ : ε ∈ Ioo 0 ρ := by
    have hcos := Real.cos_le_one (-(Real.pi / 2) *
      DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (rstar^2))
    have hrpos : 0 < rstar := (half_pos (rootRadius_pos m hm)).trans hrstar.1
    have hεr : ε ≤ rstar := by
      have hh := mul_le_mul_of_nonneg_left hcos hrpos.le
      change f rstar ≤ rstar * 1 at hh
      rw [hfroot, mul_one] at hh
      exact hh
    exact ⟨hε.1, hεr.trans_lt hrstar.2⟩
  obtain ⟨ru, hru, huniq⟩ := CapTwoScalarRoot.exists_unique_radial_scalar_root ρ (rootRadius_pos m hm) ε heρ
  have align (r : ℝ) (hr : r ∈ Ioo (ρ / 2) ρ) (hf : f r = ε) : r = rstar :=
    (huniq r ⟨hr, hf⟩).trans (huniq rstar ⟨hrstar, hfroot⟩).symm
  obtain ⟨rH, hrH, hfH, hHcont, hHends, hHzero⟩ := hH ε heH
  change f rH = ε at hfH
  have erH : rH = rstar := align rH hrH hfH
  subst rH
  obtain ⟨rS, hrS, hfS, hh0, hYsign, hRsign⟩ := hSign ε heS
  change f rS = ε at hfS
  have erS : rS = rstar := align rS hrS hfS
  subst rS
  let H := fun z : ℝ × (ℝ × unitInterval) =>
    ![(1 - z.1) * (c z.2.2 - p z.2.1) 0 + z.1 * (Δ * (z.2.2 : ℝ) - rstar),
      (1 - z.1) * (c z.2.2 - p z.2.1) 1 + z.1 * (-z.2.1)]
  change ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ
    (Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) ×ˢ
      {u : unitInterval | Δ * (u : ℝ) ∈ Icc (ρ / 2) ρ})) at hHcont
  have hY (q : U) : S.symm q.val.1 ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) :=
    ⟨(hcoords q q.property).1.1.le, (hcoords q q.property).1.2.le⟩
  have hR (q : U) : V.symm q.val.2 ∈ Icc (ρ / 2) ρ :=
    ⟨(hcoords q q.property).2.1.1.le, (hcoords q q.property).2.1.2.le⟩
  let u : U → unitInterval := fun q => ⟨V.symm q.val.2 / Δ, by
    have hr := hR q
    have hrpos : 0 ≤ V.symm q.val.2 := (half_pos (rootRadius_pos m hm)).le.trans hr.1
    exact ⟨div_nonneg hrpos hΔ.le,
      (div_le_one hΔ).mpr (hr.2.trans hρΔ.le)⟩⟩
  have hΔu (q : U) : Δ * (u q : ℝ) = V.symm q.val.2 := by
    change Δ * (V.symm q.val.2 / Δ) = V.symm q.val.2
    field_simp [ne_of_gt hΔ]
  have hucont : Continuous u := by
    have hv : Continuous (fun q : U => V.symm q.val.2) :=
      V.symm.continuous.comp (continuous_snd.comp continuous_subtype_val)
    exact (hv.div_const Δ).subtype_mk _
  have hucore (q : U) : clockDifference m hm ε q =
      TargetLinkingGaussMap.r3ToE3 (c (u q) - p (S.symm q.val.1)) := by
    have hSsmall : ∀ y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2),
        ∃ s : unitInterval, (s : ℝ) = S y ∧ boundaryCoreLoop m hm 0 s = bowlInclusion m hm
          (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm (portSource m hm 2 y)) := by
      intro y hy
      obtain ⟨hb, s, hs, hA, hclosed⟩ := hSc y hy
      exact ⟨s, hs, hA⟩
    have hVsmall : ∀ r ∈ Icc (ρ / 2) ρ,
        ∃ u v : unitInterval, (u : ℝ) = r / Δ ∧ (v : ℝ) = V r ∧
          boundaryCoreLoop m hm 1 v = physicalCorePath m hm 1 u := by
      intro r hr
      obtain ⟨u, v, hu, hv, huo, hvo, huv, hΔu, hact, hθ, hc, hB, hclosed⟩ := hVc r hr
      exact ⟨u, v, hu, hv, hB⟩
    obtain ⟨u', hu', hD⟩ := actual_clock_difference m hm ε S V hSsmall hVsmall q (hY q) (hR q)
    have heq : u' = u q := by apply Subtype.ext; exact hu'
    simpa only [heq] using hD
  have hxy (q : U) : (c (u q) - p (S.symm q.val.1)) 1 = -h (S.symm q.val.1) ∧
      (S.symm q.val.1 = 0 → (c (u q) - p (S.symm q.val.1)) 0 = f (V.symm q.val.2) - ε) := by
    obtain ⟨u', v', hu', hv', huo, hvo, huv, hΔu', hact, hθ, hc, hB, hclosed⟩ := hVc (V.symm q.val.2) (hR q)
    have heq : u' = u q := by apply Subtype.ext; exact hu'
    subst u'
    rw [hθ] at hc
    have hp := PortTwoCoordinates.capTwo_rawNormalOffset_coordinates m hm ε (S.symm q.val.1) (hY q)
    constructor
    · change c (u q) 1 - p (S.symm q.val.1) 1 = -h (S.symm q.val.1)
      change portTwoShearRemoval m hm 1
        (physicalCorePath m hm 1 (u q) : DoubleTwistSeifertPositiveBandSurface.Space) 1 -
        KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
          (bowlInclusion m hm (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
            (portSource m hm 2 (S.symm q.val.1)))) 1 = _
      rw [hc, hp]
      change -2 - (-2 + S.symm q.val.1 - ε * deriv (endClock m hm 2) (S.symm q.val.1) /
        Real.sqrt (1 + (deriv (endClock m hm 2) (S.symm q.val.1))^2)) = _
      dsimp only [h]
      ring
    · intro hy0
      change c (u q) 0 - p (S.symm q.val.1) 0 = _
      rw [hy0]
      change portTwoShearRemoval m hm 1
        (physicalCorePath m hm 1 (u q) : DoubleTwistSeifertPositiveBandSurface.Space) 0 -
        KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
          (bowlInclusion m hm (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
            (portSource m hm 2 0))) 0 = _
      rw [hc, CapTwoHorizontalPair.capTwo_rawNormalOffset_zero m hm ε]
      change portX m hm 2 0 + f (V.symm q.val.2) - (portX m hm 2 0 + ε) = _
      ring
  let φ : unitInterval × U → ℝ × (ℝ × unitInterval) := fun z =>
    ((z.1 : ℝ), (S.symm z.2.val.1, u z.2))
  have hφ : Continuous φ := by
    have ht : Continuous (fun z : unitInterval × U => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hy : Continuous (fun z : unitInterval × U => S.symm z.2.val.1) :=
      S.symm.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    exact ht.prodMk (hy.prodMk (hucont.comp continuous_snd))
  have hφmem (z : unitInterval × U) : φ z ∈ Icc (0 : ℝ) 1 ×ˢ
      (Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) ×ˢ
        {u : unitInterval | Δ * (u : ℝ) ∈ Icc (ρ / 2) ρ}) := by
    refine ⟨z.1.property, hY z.2, ?_⟩
    change Δ * (u z.2 : ℝ) ∈ Icc (ρ / 2) ρ
    rw [hΔu]
    exact hR z.2
  have hE : Continuous (fun z : unitInterval × U => H (φ z)) := by
    have hc := hHcont.comp_continuous hφ hφmem
    exact hc.congr (fun _ => rfl)
  let E : C(unitInterval × U, Fin 2 → ℝ) := ⟨fun z => H (φ z), hE⟩
  let Fswap : C(U, NorthEquatorPlaneZ) := {
    toFun q := (q.val.2 - V rstar) • northEquatorVectorZ 0 + (q.val.1 - S 0) • northEquatorVectorZ 1
    continuous_toFun := by
      have hv : Continuous (fun q : U => q.val.2) := continuous_snd.comp continuous_subtype_val
      have hs : Continuous (fun q : U => q.val.1) := continuous_fst.comp continuous_subtype_val
      have hb0 : Continuous (fun _ : U => northEquatorVectorZ 0) := continuous_const
      have hb1 : Continuous (fun _ : U => northEquatorVectorZ 1) := continuous_const
      have hcV : Continuous (fun _ : U => V rstar) := continuous_const
      have hcS : Continuous (fun _ : U => S 0) := continuous_const
      exact ((hv.sub hcV).smul hb0).add ((hs.sub hcS).smul hb1) }
  let Kfun : unitInterval × U → NorthEquatorPlaneZ := fun z =>
    ((1 - (z.1 : ℝ)) * α z.2 * E z 0 + (z.1 : ℝ) * (z.2.val.2 - V rstar)) • northEquatorVectorZ 0 +
    ((1 - (z.1 : ℝ)) * α z.2 * E z 1 + (z.1 : ℝ) * (z.2.val.1 - S 0)) • northEquatorVectorZ 1
  have hKcont : Continuous Kfun := by
    have ht : Continuous (fun z : unitInterval × U => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hα : Continuous (fun z : unitInterval × U => α z.2) := α.continuous.comp continuous_snd
    have hone : Continuous (fun _ : unitInterval × U => (1 : ℝ)) := continuous_const
    have h0 : Continuous (fun z : unitInterval × U => E z 0) := (continuous_apply 0).comp E.continuous
    have h1 : Continuous (fun z : unitInterval × U => E z 1) := (continuous_apply 1).comp E.continuous
    have hv : Continuous (fun z : unitInterval × U => z.2.val.2 - V rstar) :=
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).sub continuous_const
    have hs : Continuous (fun z : unitInterval × U => z.2.val.1 - S 0) :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).sub continuous_const
    have hb0 : Continuous (fun _ : unitInterval × U => northEquatorVectorZ 0) := continuous_const
    have hb1 : Continuous (fun _ : unitInterval × U => northEquatorVectorZ 1) := continuous_const
    have hk0 := ((((hone.sub ht).mul hα).mul h0).add (ht.mul hv)).smul hb0
    have hk1 := ((((hone.sub ht).mul hα).mul h1).add (ht.mul hs)).smul hb1
    exact hk0.add hk1
  have hK0 (q : U) : Kfun (0, q) = F₀ q := by
    have he0 := congrArg (fun w : Fin 2 → ℝ => w 0) (hHends (S.symm q.val.1) (u q)).1
    have he1 := congrArg (fun w : Fin 2 → ℝ => w 1) (hHends (S.symm q.val.1) (u q)).1
    change E (0, q) 0 = (c (u q) - p (S.symm q.val.1)) 0 at he0
    change E (0, q) 1 = (c (u q) - p (S.symm q.val.1)) 1 at he1
    change ((1 - (0 : ℝ)) * α q * E (0, q) 0 + 0 * (q.val.2 - V rstar)) • northEquatorVectorZ 0 +
      ((1 - (0 : ℝ)) * α q * E (0, q) 1 + 0 * (q.val.1 - S 0)) • northEquatorVectorZ 1 = F₀ q
    simp only [sub_zero, one_mul, zero_mul, add_zero, he0, he1]
    rw [hFscale q, projection_decomposition, hucore q]
    change (α q * (c (u q) - p (S.symm q.val.1)) 0) • northEquatorVectorZ 0 +
      (α q * (c (u q) - p (S.symm q.val.1)) 1) • northEquatorVectorZ 1 =
        α q • ((c (u q) - p (S.symm q.val.1)) 0 • northEquatorVectorZ 0 +
          (c (u q) - p (S.symm q.val.1)) 1 • northEquatorVectorZ 1)
    rw [smul_add, smul_smul, smul_smul]
  have hK1 (q : U) : Kfun (1, q) = Fswap q := by
    change ((1 - (1 : ℝ)) * α q * E (1, q) 0 + 1 * (q.val.2 - V rstar)) • northEquatorVectorZ 0 +
      ((1 - (1 : ℝ)) * α q * E (1, q) 1 + 1 * (q.val.1 - S 0)) • northEquatorVectorZ 1 = _
    simp only [sub_self, zero_mul, one_mul, zero_add] <;> rfl
  let K : F₀.Homotopy Fswap := {
    toFun := Kfun
    continuous_toFun := hKcont
    map_zero_left := hK0
    map_one_left := hK1 }
  refine ⟨S, V, hSf, hVf, rstar, hrstar, hfroot, hnorth, U, hU, ha, hwin,
    hSouth, F₀, Fswap, hF₀, (fun _ => rfl), K, ?_⟩
  intro τ q
  constructor
  · intro hz
    change Kfun (τ, q) = 0 at hz
    have hk := (plane_pair_zero _ _).mp hz
    by_cases hy0 : S.symm q.val.1 = 0
    · by_cases hr0 : V.symm q.val.2 = rstar
      · apply Prod.ext
        · calc
            q.val.1 = S (S.symm q.val.1) := (S.apply_symm_apply _).symm
            _ = S 0 := by rw [hy0]
        · calc
            q.val.2 = V (V.symm q.val.2) := (V.apply_symm_apply _).symm
            _ = V rstar := by rw [hr0]
      · have hrad := hRsign (V.symm q.val.2) (hR q) hr0
        change 0 < (V.symm q.val.2 - rstar) * (f (V.symm q.val.2) - ε) at hrad
        have he0 : E (τ, q) 0 = (1 - (τ : ℝ)) * (f (V.symm q.val.2) - ε) +
            (τ : ℝ) * (V.symm q.val.2 - rstar) := by
          change (1 - (τ : ℝ)) * (c (u q) - p (S.symm q.val.1)) 0 +
            (τ : ℝ) * (Δ * (u q : ℝ) - rstar) = _
          rw [(hxy q).2 hy0, hΔu]
        have hEs : 0 < (V.symm q.val.2 - rstar) * E (τ, q) 0 := by
          rw [he0]
          exact scalar_blend_sign (f (V.symm q.val.2) - ε) (V.symm q.val.2 - rstar) τ
            (by simpa only [mul_comm] using hrad) τ.property
        have hVs := inverse_second_sign V hVm q.val.2 rstar hr0
        have hpos := weighted_sign (V.symm q.val.2 - rstar) (E (τ, q) 0)
          (q.val.2 - V rstar) (α q) τ hEs hVs (hαpos q) τ.property
        rw [hk.1, mul_zero] at hpos
        exact False.elim ((lt_irrefl 0) hpos)
    · have hys := hYsign (S.symm q.val.1) (hY q) hy0
      change 0 < S.symm q.val.1 * h (S.symm q.val.1) at hys
      have he1 : E (τ, q) 1 = (1 - (τ : ℝ)) * (-h (S.symm q.val.1)) +
          (τ : ℝ) * (-S.symm q.val.1) := by
        change (1 - (τ : ℝ)) * (c (u q) - p (S.symm q.val.1)) 1 +
          (τ : ℝ) * (-S.symm q.val.1) = _
        rw [(hxy q).1]
      have hEs : 0 < (-S.symm q.val.1) * E (τ, q) 1 := by
        rw [he1]
        apply scalar_blend_sign (-h (S.symm q.val.1)) (-S.symm q.val.1) τ _ τ.property
        nlinarith [hys]
      have hSs := inverse_first_sign S hSa q.val.1 hy0
      have hpos := weighted_sign (-S.symm q.val.1) (E (τ, q) 1)
        (q.val.1 - S 0) (α q) τ hEs hSs (hαpos q) τ.property
      rw [hk.2, mul_zero] at hpos
      exact False.elim ((lt_irrefl 0) hpos)
  · intro heq
    have hy0 : S.symm q.val.1 = 0 := by rw [heq]; exact S.symm_apply_apply 0
    have hr0 : V.symm q.val.2 = rstar := by rw [heq]; exact V.symm_apply_apply rstar
    have hu0 : Δ * (u q : ℝ) = rstar := (hΔu q).trans hr0
    have hezero : E (τ, q) = 0 := by
      change H ((τ : ℝ), (S.symm q.val.1, u q)) = 0
      exact (hHzero τ τ.property (S.symm q.val.1) (hY q) (u q)
        (by rw [hΔu]; exact hR q)).2 ⟨hy0, hu0⟩
    change Kfun (τ, q) = 0
    dsimp only [Kfun]
    rw [hezero, heq]
    change ((1 - (τ : ℝ)) * α q * 0 + (τ : ℝ) * (V rstar - V rstar)) • northEquatorVectorZ 0 +
      ((1 - (τ : ℝ)) * α q * 0 + (τ : ℝ) * (S 0 - S 0)) • northEquatorVectorZ 1 = 0
    simp only [mul_zero, sub_self, add_zero, zero_smul, zero_add]

end KnotHolonomy.ProofExecution20261018.Task0302.ActualTenNorthChart

#check KnotHolonomy.ProofExecution20261018.Task0302.ActualTenNorthChart.exists_actual_north_chart_scaling
#print axioms KnotHolonomy.ProofExecution20261018.Task0302.ActualTenNorthChart.exists_actual_north_chart_scaling
#print KnotHolonomy.ProofExecution20261018.Task0302.ActualTenNorthChart.exists_actual_north_chart_scaling
#check KnotHolonomy.ProofExecution20261018.Task0302.ActualTenNorthChart.exists_actual_ordered_clock_puncture_homotopy
#print axioms KnotHolonomy.ProofExecution20261018.Task0302.ActualTenNorthChart.exists_actual_ordered_clock_puncture_homotopy
#print KnotHolonomy.ProofExecution20261018.Task0302.ActualTenNorthChart.exists_actual_ordered_clock_puncture_homotopy
