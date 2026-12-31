import KnotHolonomy.ProofExecution20261018.Task0302CoreBoundary

/-! Uniform small-size closure of actual core-first / boundary-second avoidance.
The original raw time is -epsilon. No cap-collar, fibre, degree, or original
Gauss integer is computed here, and no pointwise claim is transported by class equality. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.UniformCoreBoundary
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap TargetSeifertPairing IntegralTorusGaussCycle IntegralHurewiczSphere2
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertGlobalPortSources BowlConnector StemRemoval BoundaryGauss CoreBoundary
variable (m : ℕ) (hm : 0 < m)
private def northRay : Set TargetLinkingGaussMap.E3 :=
  {v | v 0 = 0 ∧ v 1 = 0 ∧ 0 ≤ v 2}

private theorem northRay_isClosed : IsClosed northRay := by
  have h0 : Continuous (fun v : TargetLinkingGaussMap.E3 => v 0) := by fun_prop
  have h1 : Continuous (fun v : TargetLinkingGaussMap.E3 => v 1) := by fun_prop
  have h2 : Continuous (fun v : TargetLinkingGaussMap.E3 => v 2) := by fun_prop
  exact (isClosed_eq h0 continuous_const).inter
    ((isClosed_eq h1 continuous_const).inter (isClosed_le continuous_const h2))

private theorem not_mem_northRay (d : TargetLinkingGaussMap.E3) (hd : d ≠ 0) (hz : d 2 ≤ 0) :
    d ∉ northRay := by
  rintro ⟨h0, h1, h2⟩
  have he2 : d 2 = 0 := le_antisymm hz h2
  apply hd
  ext i
  fin_cases i <;> simp_all

private theorem gauss_eq_e3_mem_northRay (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (x y : PositiveCarrier m hm)
    (he : (carrierPairGaussMap m hm ε hε (x, y) : TargetLinkingGaussMap.E3) =
      r3ToE3 ![0, 0, 1]) : carrierPairDifference m hm ε (x, y) ∈ northRay := by
  let d := carrierPairDifference m hm ε (x, y)
  have hd : d ≠ 0 := carrierPairDifference_ne_zero m hm ε hε (x, y)
  have hscale : ‖d‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hd)
  have h0 := congrArg (fun v : TargetLinkingGaussMap.E3 => v 0) he
  have h1 := congrArg (fun v : TargetLinkingGaussMap.E3 => v 1) he
  have h2 := congrArg (fun v : TargetLinkingGaussMap.E3 => v 2) he
  change ‖d‖⁻¹ * d 0 = 0 at h0
  change ‖d‖⁻¹ * d 1 = 0 at h1
  change ‖d‖⁻¹ * d 2 = 1 at h2
  refine ⟨(mul_eq_zero.mp h0).resolve_left hscale, (mul_eq_zero.mp h1).resolve_left hscale, ?_⟩
  by_contra hneg
  have hz := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg d)) (lt_of_not_ge hneg).le
  linarith

private def coreBoundaryDifference (p : Fin 2) :
    C(ℝ × (unitInterval × Circle), TargetLinkingGaussMap.E3) where
  toFun q := carrierPairDifference m hm q.1
    (physicalCorePath m hm p q.2.1, bowlInclusion m hm (bowlBoundaryCircle m hm q.2.2))
  continuous_toFun := by
    have hc : Continuous (fun q : ℝ × (unitInterval × Circle) => physicalCorePath m hm p q.2.1) :=
      (physicalCorePath m hm p).continuous.comp continuous_snd.fst
    have hb : Continuous (fun q : ℝ × (unitInterval × Circle) =>
        (bowlInclusion m hm (bowlBoundaryCircle m hm q.2.2) :
          DoubleTwistSeifertPositiveBandSurface.Space)) :=
      continuous_subtype_val.comp (((bowlInclusion m hm).continuous.comp
        (bowlBoundaryCircle_continuous m hm)).comp continuous_snd.snd)
    change Continuous (fun q : ℝ × (unitInterval × Circle) =>
      r3ToE3 (bowlInclusion m hm (bowlBoundaryCircle m hm q.2.2) :
        DoubleTwistSeifertPositiveBandSurface.Space) -
      r3ToE3 ((physicalCorePath m hm p q.2.1 : DoubleTwistSeifertPositiveBandSurface.Space) +
        (-q.1) • positiveUnitNormal m hm (physicalCorePath m hm p q.2.1)))
    exact (r3ToE3.continuous.comp hb).sub (r3ToE3.continuous.comp
      ((continuous_subtype_val.comp hc).add (continuous_fst.neg.smul
        ((positiveUnitNormal_continuous m hm).comp hc))))

private theorem coreBoundaryDifference_height (p : Fin 2) (ε : ℝ) (s : unitInterval) (z : Circle) :
    coreBoundaryDifference m hm p (ε, (s, z)) 2 =
      -(physicalCorePath m hm p s : DoubleTwistSeifertPositiveBandSurface.Space) 2 +
        ε * positiveUnitNormal m hm (physicalCorePath m hm p s) 2 := by
  change (bowlBoundaryCircle m hm z : DoubleTwistSeifertPositiveBandSurface.Space) 2 -
    ((physicalCorePath m hm p s : DoubleTwistSeifertPositiveBandSurface.Space) 2 +
      (-ε) * positiveUnitNormal m hm (physicalCorePath m hm p s) 2) = _
  rw [BoundaryPlane.bowlBoundaryCircle_height_zero]
  ring

private theorem exists_core_boundary_radius (p : Fin 2) :
    ∃ η : ℝ, 0 < η ∧
      ∀ ε (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)), ε < η →
        ∀ s : unitInterval, ∀ z : Circle,
          (carrierPairGaussMap m hm ε hε
            (physicalCorePath m hm p s, bowlInclusion m hm (bowlBoundaryCircle m hm z)) :
            TargetLinkingGaussMap.E3) ≠ r3ToE3 ![0, 0, 1] := by
  have h0 : {s : unitInterval | positiveUnitNormal m hm (physicalCorePath m hm p s) 2 ≤ 0} ∈ 𝓝 0 := by
    change ∀ᶠ (s : unitInterval) in 𝓝 (0 : unitInterval),
      positiveUnitNormal m hm (physicalCorePath m hm p s) 2 ≤ 0
    have he := physicalCorePath_endpoint_normal_height_nonpos m hm p 0
    change ∀ᶠ (s : unitInterval) in 𝓝 (0 : unitInterval),
      positiveUnitNormal m hm (physicalCorePath m hm p s) 2 ≤ 0 at he
    exact he
  have h1 : {s : unitInterval | positiveUnitNormal m hm (physicalCorePath m hm p s) 2 ≤ 0} ∈ 𝓝 1 := by
    change ∀ᶠ (s : unitInterval) in 𝓝 (1 : unitInterval),
      positiveUnitNormal m hm (physicalCorePath m hm p s) 2 ≤ 0
    have he := physicalCorePath_endpoint_normal_height_nonpos m hm p 1
    change ∀ᶠ (s : unitInterval) in 𝓝 (1 : unitInterval),
      positiveUnitNormal m hm (physicalCorePath m hm p s) 2 ≤ 0 at he
    exact he
  obtain ⟨U0, hU0sub, hU0open, hU0mem⟩ := mem_nhds_iff.mp h0
  obtain ⟨U1, hU1sub, hU1open, hU1mem⟩ := mem_nhds_iff.mp h1
  let K : Set unitInterval := (U0 ∪ U1)ᶜ
  have hK : IsCompact K := (hU0open.union hU1open).isClosed_compl.isCompact
  have haway : ∀ y ∈ K ×ˢ (univ : Set Circle),
      coreBoundaryDifference m hm p (0, y) ∉ northRay := by
    rintro ⟨s, z⟩ ⟨hs, _⟩
    have hs0 : s ≠ 0 := by
      intro he
      apply hs
      exact Or.inl (by simpa only [he] using hU0mem)
    have hs1 : s ≠ 1 := by
      intro he
      apply hs
      exact Or.inr (by simpa only [he] using hU1mem)
    have hnB : (physicalCorePath m hm p s : DoubleTwistSeifertPositiveBandSurface.Space) ∉
        negativeBowlSet m hm := by
      rw [physicalCorePath_mem_bowl_iff]
      exact not_or.mpr ⟨hs0, hs1⟩
    have hd : coreBoundaryDifference m hm p (0, (s, z)) ≠ 0 := by
      intro he
      change r3ToE3 (bowlBoundaryCircle m hm z : DoubleTwistSeifertPositiveBandSurface.Space) -
        r3ToE3 (rawNormalOffset m hm (-0) (physicalCorePath m hm p s)) = 0 at he
      have heq : (bowlBoundaryCircle m hm z : DoubleTwistSeifertPositiveBandSurface.Space) =
          (physicalCorePath m hm p s : DoubleTwistSeifertPositiveBandSurface.Space) := by
        apply r3ToE3_injective
        simpa only [neg_zero, rawNormalOffset_zero] using sub_eq_zero.mp he
      exact hnB (heq ▸ (bowlBoundaryCircle m hm z).property)
    apply not_mem_northRay _ hd
    rw [coreBoundaryDifference_height]
    nlinarith [physicalCorePath_height_nonneg m hm p s]
  have hpre : IsClosed {q : ℝ × (unitInterval × Circle) |
      coreBoundaryDifference m hm p q ∈ northRay} :=
    northRay_isClosed.preimage (coreBoundaryDifference m hm p).continuous
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y ∈ K ×ˢ (univ : Set Circle),
      coreBoundaryDifference m hm p (ε, y) ∉ northRay := by
    apply (hK.prod (isCompact_univ : IsCompact (univ : Set Circle))).eventually_forall_of_forall_eventually
    intro y hy
    exact hpre.compl_mem_nhds (haway y hy)
  obtain ⟨η, hη, hηall⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨η, hη, ?_⟩
  intro ε hε hsmall s z he
  have hray := gauss_eq_e3_mem_northRay m hm ε hε
    (physicalCorePath m hm p s) (bowlInclusion m hm (bowlBoundaryCircle m hm z)) he
  change coreBoundaryDifference m hm p (ε, (s, z)) ∈ northRay at hray
  by_cases hs : s ∈ U0 ∪ U1
  · have hnormal : positiveUnitNormal m hm (physicalCorePath m hm p s) 2 ≤ 0 := by
      rcases hs with hs | hs
      · exact hU0sub hs
      · exact hU1sub hs
    have hz : coreBoundaryDifference m hm p (ε, (s, z)) 2 ≤ 0 := by
      rw [coreBoundaryDifference_height]
      have := mul_nonpos_of_nonneg_of_nonpos hε.1.le hnormal
      linarith [physicalCorePath_height_nonneg m hm p s]
    exact not_mem_northRay _ (carrierPairDifference_ne_zero m hm ε hε _) hz hray
  · have hdist : dist ε (0 : ℝ) < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]
      exact hsmall
    exact hηall hdist (s, z) ⟨hs, mem_univ z⟩ hray

/-- One actual positive threshold works for both physical labels, every closed
core clock and every boundary point, at every smaller positive epsilon. -/
theorem exists_uniform_core_boundary_avoid :
    ∃ δ : ℝ, ∃ hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm), δ ≤ 1 ∧
      ∀ ε (hεδ : ε ∈ Ioo 0 δ) (p : Fin 2) (s : unitInterval) (z : Circle),
        (carrierPairGaussMap m hm ε ⟨hεδ.1, lt_trans hεδ.2 hδ.2⟩
          (physicalCorePath m hm p s, bowlInclusion m hm (bowlBoundaryCircle m hm z)) :
          TargetLinkingGaussMap.E3) ≠ r3ToE3 ![0, 0, 1] := by
  obtain ⟨η0, hη0, h0⟩ := exists_core_boundary_radius m hm 0
  obtain ⟨η1, hη1, h1⟩ := exists_core_boundary_radius m hm 1
  have hsize := PortCoordinate.smallGaussSize_admissible_and_le_one m hm
  let δ := min (PortCoordinate.smallGaussSize m hm) (min η0 η1)
  have hδpos : 0 < δ := lt_min hsize.1.1 (lt_min hη0 hη1)
  have hδsize : δ ≤ PortCoordinate.smallGaussSize m hm := min_le_left _ _
  have hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) :=
    ⟨hδpos, lt_of_le_of_lt hδsize hsize.1.2⟩
  refine ⟨δ, hδ, le_trans hδsize hsize.2, ?_⟩
  intro ε hεδ p s z
  have hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) :=
    ⟨hεδ.1, lt_trans hεδ.2 hδ.2⟩
  have hε0 : ε < η0 := lt_of_lt_of_le hεδ.2
    (le_trans (min_le_right _ _) (min_le_left η0 η1))
  have hε1 : ε < η1 := lt_of_lt_of_le hεδ.2
    (le_trans (min_le_right _ _) (min_le_right η0 η1))
  fin_cases p
  · exact h0 ε hε hε0 s z
  · exact h1 ε hε hε1 s z
private theorem opposite_core_ne_e3 (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1)
    (p q : Fin 2) (hpq : p ≠ q) (s t : unitInterval) :
    (carrierPairGaussMap m hm ε hε (physicalCorePath m hm p s, physicalCorePath m hm q t) :
      TargetLinkingGaussMap.E3) ≠ r3ToE3 ![0, 0, 1] := by
  have hsmall : |ε| < 2 := by rw [abs_of_pos hε.1]; linarith
  intro he
  have hray := gauss_eq_e3_mem_northRay m hm ε hε _ _ he
  exact PortCoordinate.carrierPairDifference_opposite_physicalCore_coordinate_one_ne_zero
    m hm ε hsmall p q hpq s t hray.2.1

private theorem loopGauss_apply (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (s t : unitInterval) :
    carrierLoopGaussMap m hm ε hε
      (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))))
      (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (1 : Fin 2))))
      (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)) =
    carrierPairGaussMap m hm ε hε
      (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2)) s,
       boundaryCoreLoop m hm (Fin.rev (1 : Fin 2)) t) := by
  change carrierPairGaussMap m hm ε hε
    (closedLoopMap _ ((s : ℝ) : LoopCircle), closedLoopMap _ ((t : ℝ) : LoopCircle)) = _
  simp only [closedLoopMap_apply]

private theorem open_core_clock (s : unitInterval) (hs : ¬ boundaryClock s) :
    (s : ℝ) ∈ Ioo (1 / 2) (3 / 4) := by
  change ¬ ((s : ℝ) ≤ 1 / 2 ∨ 3 / 4 ≤ (s : ℝ)) at hs
  exact ⟨lt_of_not_ge (not_or.mp hs).1, lt_of_not_ge (not_or.mp hs).2⟩

/-- Below the same produced threshold, every original(0,1) north hit is in the
boundary-first/open-core-second strip, with the same original integral class. -/
theorem exists_uniform_original01_one_strip_and_class :
    ∃ δ : ℝ, ∃ hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm), δ ≤ 1 ∧
      ∀ ε (hεδ : ε ∈ Ioo 0 δ),
        let hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) :=
          ⟨hεδ.1, lt_trans hεδ.2 hδ.2⟩
        (∀ s t : unitInterval,
          (carrierLoopGaussMap m hm ε hε
            (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))))
            (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (1 : Fin 2))))
            (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)) : TargetLinkingGaussMap.E3) =
              r3ToE3 ![0, 0, 1] → boundaryClock s ∧ (t : ℝ) ∈ Ioo (1 / 2) (3 / 4)) ∧
        actualGauss2ClassZ m hm 0 1 =
          mappedTorus2ClassZ (carrierLoopGaussMap m hm ε hε
            (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))))
            (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (1 : Fin 2))))) := by
  obtain ⟨δ, hδ, hδle, havoid⟩ := exists_uniform_core_boundary_avoid m hm
  refine ⟨δ, hδ, hδle, ?_⟩
  intro ε hεδ
  let hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) :=
    ⟨hεδ.1, lt_trans hεδ.2 hδ.2⟩
  have hεle : ε ≤ 1 := le_trans hεδ.2.le hδle
  refine ⟨?_, StemRemoval.actualGaussClass_eq_boundaryCoreLoops m hm ε hε 0 1⟩
  intro s t he
  have ht : ¬ boundaryClock t := by
    intro ht
    by_cases hs : boundaryClock s
    · exact boundaryLoopGauss_boundary_boundary_ne_e3 m hm ε hε 0 1 s t hs ht he
    · have hsc := open_core_clock s hs
      obtain ⟨z, hz⟩ := boundaryCoreLoop_boundaryClock m hm (Fin.rev (1 : Fin 2)) t ht
      rw [loopGauss_apply, boundaryCoreLoop_coreClock m hm (Fin.rev (0 : Fin 2)) s hsc, hz] at he
      exact havoid ε hεδ 1 _ z (by simpa using he)
  have htc := open_core_clock t ht
  have hs : boundaryClock s := by
    by_contra hs
    have hsc := open_core_clock s hs
    rw [loopGauss_apply, boundaryCoreLoop_coreClock m hm (Fin.rev (0 : Fin 2)) s hsc,
      boundaryCoreLoop_coreClock m hm (Fin.rev (1 : Fin 2)) t htc] at he
    exact opposite_core_ne_e3 m hm ε hε hεle (Fin.rev (0 : Fin 2)) (Fin.rev (1 : Fin 2))
      (by decide) _ _ he
  exact ⟨hs, htc⟩

#check exists_uniform_core_boundary_avoid
#check exists_uniform_original01_one_strip_and_class
#print axioms exists_uniform_core_boundary_avoid
#print axioms exists_uniform_original01_one_strip_and_class
#print exists_uniform_core_boundary_avoid
end KnotHolonomy.ProofExecution20261018.Task0302.UniformCoreBoundary
