import KnotHolonomy.ProofExecution20261018.Task0302BoundaryGauss

/-! Actual whole-core / boundary avoidance at one produced admissible size.
The first carrier is pushed at raw time -epsilon. No north fibre, degree,
or original Gauss integer is computed by this module. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.CoreBoundary
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap TargetSeifertPairing IntegralTorusGaussCycle IntegralHurewiczSphere2
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertGlobalPortSources BowlConnector StemRemoval BoundaryGauss
open DoubleTwistSeifertCarrierEndTrimming (endRadius_pos)
variable (m : ℕ) (hm : 0 < m)

/-- The original full physical core, including its two port pieces, has nonnegative height. -/
theorem physicalCorePath_height_nonneg (p : Fin 2) (s : unitInterval) :
    0 ≤ (physicalCorePath m hm p s : DoubleTwistSeifertPositiveBandSurface.Space) 2 := by
  change 0 ≤ finalBand m hm p (bandRectangleHomeomorph m hm (s, zeroWidth)) 2
  exact finalBand_nonnegative m hm p _ (bandRectangleHomeomorph m hm (s, zeroWidth)).property

/-- The actual full core meets the original Bowl exactly at its two endpoints. -/
theorem physicalCorePath_mem_bowl_iff (p : Fin 2) (s : unitInterval) :
    (physicalCorePath m hm p s : DoubleTwistSeifertPositiveBandSurface.Space) ∈ negativeBowlSet m hm ↔
      s = 0 ∨ s = 1 := by
  exact bandSquare_mem_bowl_iff m hm p (s, zeroWidth)

private theorem core_endpoint_axis (p e : Fin 2) :
    (physicalCorePath m hm p (endpointClock e) : DoubleTwistSeifertPositiveBandSurface.Space) =
      portGraph m hm (physicalEnd p e) 0 := by
  have hattach : (bowlInclusion m hm (bowlAttachment m hm p e zeroWidth) :
      DoubleTwistSeifertPositiveBandSurface.Space) = portGraph m hm (physicalEnd p e) 0 := by
    change portGraph m hm (physicalEnd p e) (endY m hm p e zeroWidth) = _
    exact congrArg (portGraph m hm (physicalEnd p e))
      (show endY m hm p e zeroWidth = 0 from endY_zero m hm p e)
  fin_cases e
  · change (physicalCorePath m hm p 0 : DoubleTwistSeifertPositiveBandSurface.Space) = _
    exact (congrArg Subtype.val (physicalCorePath m hm p).source).trans hattach
  · change (physicalCorePath m hm p 1 : DoubleTwistSeifertPositiveBandSurface.Space) = _
    exact (congrArg Subtype.val (physicalCorePath m hm p).target).trans hattach

/-- At each actual endpoint, the original global normal points weakly downward
on the original core germ. This does not assert that sign on the whole core. -/
theorem physicalCorePath_endpoint_normal_height_nonpos (p e : Fin 2) :
    ∀ᶠ s in 𝓝 (endpointClock e), positiveUnitNormal m hm (physicalCorePath m hm p s) 2 ≤ 0 := by
  let a := physicalEnd p e
  let w := physicalCorePath m hm p (endpointClock e)
  have hw : (w : DoubleTwistSeifertPositiveBandSurface.Space) = portGraph m hm a 0 :=
    core_endpoint_axis m hm p e
  have hy : |(0 : ℝ)| ≤ DoubleTwistSeifertCarrierEndTrimming.endRadius m hm a := by
    simpa only [abs_zero] using (endRadius_pos m hm a).le
  have hgraph : worldGraph m hm a (0, 0) = portGraph m hm a 0 := by
    simpa only [worldGraph, neg_zero] using (portGraph_fold_axis m hm a 0).symm
  let P : Set (PositiveCarrier m hm) := {v | KnotHolonomy.Unknotting.DiagramEquivalence.PlanarLift.projection (v :
    DoubleTwistSeifertPositiveBandSurface.Space) ∈ bowlPortPriorityOpen m hm a}
  have hP : IsOpen P := (bowlPortPriorityOpen_spec m hm a).1.preimage
    (KnotHolonomy.Unknotting.DiagramEquivalence.PlanarLift.projection.continuous.comp continuous_subtype_val)
  have hwP : w ∈ P := by
    change KnotHolonomy.Unknotting.DiagramEquivalence.PlanarLift.projection (w : DoubleTwistSeifertPositiveBandSurface.Space) ∈ bowlPortPriorityOpen m hm a
    rw [hw, ← hgraph]
    exact (axisPoint_mem_endpointPairGuard m hm a 0 hy).2.2
  have hn := positiveUnitNormal_eventually_eq_bowl_axis m hm w a 0 hy hw
  have hg := graphNormal_native_eventually_zero_axis m hm a 0 hy w hw
  have hv : ∀ᶠ (v : PositiveCarrier m hm) in 𝓝 w,
      0 ≤ (v : DoubleTwistSeifertPositiveBandSurface.Space) 2 → positiveUnitNormal m hm v 2 ≤ 0 := by
    filter_upwards [hn, hg, hP.eventually_mem hwP] with v hnv hgv hp hvheight
    have heG := worldGraph_graphInverse_of_normal_zero m hm a
      (v : DoubleTwistSeifertPositiveBandSurface.Space) hgv
    have hpriority : KnotHolonomy.Unknotting.DiagramEquivalence.PlanarLift.projection (worldGraph m hm a
        (graphInverse m hm a (v : DoubleTwistSeifertPositiveBandSurface.Space))) ∈
        bowlPortPriorityOpen m hm a := by
      rw [heG]
      exact hp
    have hb := bowlOrientedNormal_worldGraph_priority m hm a _ hpriority
    rw [heG] at hb
    rw [hnv, hb]
    simp only [normalized3, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two]
    apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Real.sqrt_nonneg _))
    change -2 * (v : DoubleTwistSeifertPositiveBandSurface.Space) 2 ≤ 0
    linarith
  have hs := (physicalCorePath m hm p).continuous.continuousAt.eventually hv
  filter_upwards [hs] with s hs
  exact hs (physicalCorePath_height_nonneg m hm p s)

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

/-- A genuine original admissible epsilon works for the entire first-pushed
physical core against every second base boundary point. -/
theorem exists_small_core_boundary_avoid (p : Fin 2) :
    ∃ ε : ℝ, ∃ hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm), ε ≤ 1 ∧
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
  let ε := min (PortCoordinate.smallGaussSize m hm) (η / 2)
  have hδ := PortCoordinate.smallGaussSize_admissible_and_le_one m hm
  have hεpos : 0 < ε := lt_min hδ.1.1 (by linarith)
  have hεδ : ε ≤ PortCoordinate.smallGaussSize m hm := min_le_left _ _
  have hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) :=
    ⟨hεpos, lt_of_le_of_lt hεδ hδ.1.2⟩
  refine ⟨ε, hε, le_trans hεδ hδ.2, ?_⟩
  intro s z he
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
      have := mul_nonpos_of_nonneg_of_nonpos hεpos.le hnormal
      linarith [physicalCorePath_height_nonneg m hm p s]
    exact not_mem_northRay _ (carrierPairDifference_ne_zero m hm ε hε _) hz hray
  · have hdist : dist ε (0 : ℝ) < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hεpos]
      have : ε ≤ η / 2 := min_le_right _ _
      linarith
    exact hηall hdist (s, z) ⟨hs, mem_univ z⟩ hray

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

/-- At the same produced size the original (0,1) north hits lie in just the
boundary-first / open-core-second strip, and the original integral class is unchanged. -/
theorem exists_original01_one_strip_and_class :
    ∃ ε : ℝ, ∃ hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm), ε ≤ 1 ∧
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
  obtain ⟨ε, hε, hεle, havoid⟩ := exists_small_core_boundary_avoid m hm 1
  refine ⟨ε, hε, hεle, ?_, StemRemoval.actualGaussClass_eq_boundaryCoreLoops m hm ε hε 0 1⟩
  intro s t he
  have hclock : ∀ u : unitInterval, ¬ boundaryClock u → (u : ℝ) ∈ Ioo (1 / 2) (3 / 4) := by
    intro u hu
    change ¬ ((u : ℝ) ≤ 1 / 2 ∨ 3 / 4 ≤ (u : ℝ)) at hu
    exact ⟨lt_of_not_ge (not_or.mp hu).1, lt_of_not_ge (not_or.mp hu).2⟩
  have ht : ¬ boundaryClock t := by
    intro ht
    by_cases hs : boundaryClock s
    · exact boundaryLoopGauss_boundary_boundary_ne_e3 m hm ε hε 0 1 s t hs ht he
    · have hsc := hclock s hs
      obtain ⟨z, hz⟩ := boundaryCoreLoop_boundaryClock m hm (Fin.rev (1 : Fin 2)) t ht
      rw [loopGauss_apply, boundaryCoreLoop_coreClock m hm (Fin.rev (0 : Fin 2)) s hsc, hz] at he
      exact havoid _ z (by simpa using he)
  have htc := hclock t ht
  have hs : boundaryClock s := by
    by_contra hs
    have hsc := hclock s hs
    rw [loopGauss_apply, boundaryCoreLoop_coreClock m hm (Fin.rev (0 : Fin 2)) s hsc,
      boundaryCoreLoop_coreClock m hm (Fin.rev (1 : Fin 2)) t htc] at he
    exact opposite_core_ne_e3 m hm ε hε hεle (Fin.rev (0 : Fin 2)) (Fin.rev (1 : Fin 2))
      (by decide) _ _ he
  exact ⟨hs, htc⟩

#check physicalCorePath_height_nonneg
#check physicalCorePath_mem_bowl_iff
#check physicalCorePath_endpoint_normal_height_nonpos
#check exists_small_core_boundary_avoid
#check exists_original01_one_strip_and_class
#print axioms physicalCorePath_height_nonneg
#print axioms physicalCorePath_mem_bowl_iff
#print axioms physicalCorePath_endpoint_normal_height_nonpos
#print axioms exists_small_core_boundary_avoid
#print axioms exists_original01_one_strip_and_class
#print physicalCorePath_endpoint_normal_height_nonpos
#print exists_small_core_boundary_avoid
end KnotHolonomy.ProofExecution20261018.Task0302.CoreBoundary
