import KnotHolonomy.ProofExecution20261113.OriginalSignedUnitClockControlsWholePeriodEnergy
import KnotHolonomy.ProofExecution20261113.OriginalSignedAtomPathsHaveTheirActualCurvatureInsertionAndTubeMass
import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.AdjointTensorBorelReadout

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalSignedUnitClockControlsWholePeriodEnergy
open OriginalSignedAtomPathsHaveTheirActualCurvatureInsertionAndTubeMass
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedPrefixMassHasItsActualWholeTimeCurvatureEnergy

universe u

open private original_b2238_regions_supply_their_actual_uncut_b2481_reads from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open private actual_reference_curvature_is_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature

private theorem cylinder_clock_measurable (K : Representative) (e : Bool) :
    Measurable (endTimeCylinder K e) := by
  classical
  let Q : Set (ℝ × EndBase K e) := Prod.fst ⁻¹' Ioi (1 : ℝ)
  let r : ℝ × EndBase K e → ℝ := Q.piecewise Prod.fst (fun _ => 2)
  have hQ : MeasurableSet Q := measurableSet_Ioi.preimage measurable_fst
  have hr : Measurable r := Measurable.piecewise hQ measurable_fst measurable_const
  have h1 (x : ℝ × EndBase K e) : r x ∈ Ioi (1 : ℝ) := by
    by_cases hx : x ∈ Q
    · change Q.piecewise Prod.fst (fun _ => (2 : ℝ)) x ∈ Ioi (1 : ℝ)
      rw [piecewise_eq_of_mem Q _ _ hx]
      exact hx
    · norm_num [r, hx]
  have heq : endTimeCylinder K e = fun x => (x.2, (⟨r x, h1 x⟩ : NativeEndTime)) := by
    funext x
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      by_cases hx : 1 < x.1
      · have hxQ : x ∈ Q := hx
        simp [endTimeCylinder, r, hxQ, hx]
      · have hxQ : x ∉ Q := hx
        simp [endTimeCylinder, r, hxQ, hx]
  rw [heq]
  exact measurable_snd.prodMk hr.subtype_mk

private theorem physical_clock_preserves_restricted_volume
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c) (A : Set ℝ) (hA : MeasurableSet A) (h1 : A ⊆ Ioi 1) :
    let P := NativeP S
    letI : MeasurableSpace P := borel P
    let j := fun x : NativeEndCylinder K e => (c x).val
    MeasurePreserving (j ∘ endTimeCylinder K e)
      (((volume : Measure ℝ).restrict A).prod (endBaseVolume K ν e))
      (S.measure.restrict (j '' {x | x.2.val ∈ A})) := by
  intro P
  let _ : MeasurableSpace P := borel P
  intro j
  obtain ⟨_,ht,hj,hT,hJ⟩ := hc
  let T := endTimeProduct K e
  let μ := nativeEndCylinderVolume K ν e
  let E : Set (NativeEndCylinder K e) := {x | x.2.val ∈ A}
  let Z : Set (ℝ × EndBase K e) := Prod.fst ⁻¹' A
  have hZ : MeasurableSet Z := hA.preimage measurable_fst
  have hE : MeasurableSet E := hZ.preimage ht.measurable
  have hW : MeasurableSet (j '' E) := hj.measurableSet_image.mpr hE
  let _ : SFinite (endBaseVolume K ν e) := by dsimp [endBaseVolume]; infer_instance
  have hMapT : Measure.map T (μ.restrict E) =
      ((volume : Measure ℝ).restrict A).prod (endBaseVolume K ν e) := by
    change Measure.map T (μ.restrict (T ⁻¹' Z)) = _
    rw [← Measure.restrict_map ht.measurable hZ, hT]
    have hZA : Z = A ×ˢ (univ : Set (EndBase K e)) := by ext x; simp [Z]
    rw [hZA]
    unfold uncutRealTimeProduct
    rw [← Measure.prod_restrict, Measure.restrict_restrict_of_subset h1, Measure.restrict_univ]
  have hMapJ : Measure.map j (μ.restrict E) = S.measure.restrict (j '' E) := by
    calc
      Measure.map j (μ.restrict E) = Measure.map j (μ.restrict (j ⁻¹' (j '' E))) := by
        rw [hj.injective.preimage_image E]
      _ = (Measure.map j μ).restrict (j '' E) := (Measure.restrict_map hj.measurable hW).symm
      _ = S.measure.restrict (j '' E) := by
        rw [hJ]
        exact Measure.restrict_restrict_of_subset (by rintro _ ⟨x,_,rfl⟩; exact (c x).property)
  refine ⟨hj.measurable.comp (cylinder_clock_measurable K e), ?_⟩
  rw [← hMapT, Measure.map_map (hj.measurable.comp (cylinder_clock_measurable K e)) ht.measurable]
  have hComp : (j ∘ endTimeCylinder K e) ∘ T = j := by
    funext x
    exact congrArg j (endTimeCylinder_endTimeProduct x)
  rw [hComp, hMapJ]

private theorem original_smooth_physical_norm_measurable
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (NativeP S) := borel _
    ∀ (F : ASDClosedGraph.TwoForm S.bundle),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
        (fun q => (F q).toContinuousMultilinearMap) →
      Measurable (fun q => ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (NativeP S) := borel _
  let _ : BorelSpace (NativeP S) := ⟨rfl⟩
  intro F hF
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  let T := fun q => (F q).toContinuousMultilinearMap
  let R := AdjointTensorBorelReadout.globalReadout E J g b T
  have hR : StronglyMeasurable R :=
    AdjointTensorBorelReadout.globalReadout_stronglyMeasurable E J g b T hF
  have hn (q : NativeP S) : ‖R q‖ = ‖readOriginalFullCurvature S F q‖ := by
    rw [AdjointTensorBorelReadout.globalReadout_norm_oldCFC E J g b ASDDomains.coefficientBasis T q]
    congr 1
    rw [CFCMetricReadout.originalTensorReadout_full_value]
    simp only [readOriginalFullCurvature, CovariantWeakSobolev.weightedTensor, one_mul, T, g]
    rfl
  have heq : (fun q => ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) =
      fun q => ENNReal.ofReal ‖R q‖ := funext (fun q => congrArg ENNReal.ofReal (hn q).symm)
  rw [heq]
  exact ENNReal.measurable_ofReal.comp hR.measurable.norm

/-- Geometry-only cost for the true signed speed and the original physical norm. -/
theorem each_original_signed_atom_has_one_prior_physical_cylinder_cost :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions → (ν : ℝ) ≠ 0 →
    let P := NativeP S
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∃ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) ∧
      ∀ (e : Bool) (G : IntrinsicGenerator (ASDGeometry.endKnot (K := K) e)),
        ∃ C : Fin G.arity → ℝ, (∀ i, 0 ≤ C i) ∧
        ∀ (i : Fin G.arity) (J : Set ℝ), MeasurableSet J → J ⊆ Ioi (1 : ℝ) →
        let Y := EndBase K e
        let pt : ℝ × Y → P := fun x => (c e (endTimeCylinder K e x)).val
        let W : Set P := (fun x : NativeEndCylinder K e => (c e x).val) ''
          {x | x.2.val ∈ J}
        let μ := ((volume : Measure ℝ).restrict J).prod (endBaseVolume K ν e)
        MeasurePreserving pt μ (S.measure.restrict W) ∧
        ∀ (F : ASDClosedGraph.TwoForm S.bundle),
          (CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
            (fun q => (F q).toContinuousMultilinearMap) ∨
            ∃ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle),
              sameNativeSmoothPrototype S a A F) →
        let f : P → ℝ≥0∞ := fun q => ENNReal.ofReal ‖readOriginalFullCurvature S F q‖
        Measurable f ∧
        ∀ (δ : ℝ), 0 ≤ δ → δ ≤ 1 → ∀ (a : ℝ × ℂ → ℝ), Measurable a →
          (∀ x, ‖x.2‖ ≤ 1 → a x ∈ Icc (-δ) 1) →
        ∃ L : ℝ × ℂ → ℝ≥0∞, Measurable L ∧
          (∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 →
            L (t,z) = ∫⁻ s in Icc (0 : ℝ) 1,
              ENNReal.ofReal |a (t,z)| * f (pt (t,G.tori.q i (a (t,z) * s,z)))) ∧
          ∀ p : ℝ, 1 ≤ p →
            (∫⁻ t in J, ∫⁻ z in Metric.closedBall (0 : ℂ) 1, (L (t,z)) ^ p) ≤
              ENNReal.ofReal (C i) * ∫⁻ q in W, f q ^ p ∂S.measure := by
  classical
  intro K d ν omega S hS hν P
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  obtain ⟨_,_,c,hc⟩ := original_b2238_regions_supply_their_actual_uncut_b2481_reads S hS
  refine ⟨c,hc,?_⟩
  intro e G
  let Kₑ := ASDGeometry.endKnot (K := K) e
  have hNativeMass :=
    the_same_original_atom_has_its_actual_signed_curvature_paths_and_integrated_tube_bound.2 Kₑ G ν hν
  choose C hC hmass using hNativeMass
  refine ⟨C,hC,?_⟩
  intro i J hJ hJ1 Y pt W μ
  have hPt : MeasurePreserving pt μ (S.measure.restrict W) :=
    physical_clock_preserves_restricted_volume S e (c e) (hc e) J hJ hJ1
  refine ⟨hPt,?_⟩
  intro F hF f
  have hTensor : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
      (fun q => (F q).toContinuousMultilinearMap) := by
    rcases hF with hSmooth | ⟨_a,A,hCore⟩
    · exact hSmooth
    · exact actual_reference_curvature_is_smooth S.bundle S.adjoint A F hCore.2.1
  have hf : Measurable f := original_smooth_physical_norm_measurable S F hTensor
  refine ⟨hf,?_⟩
  intro δ _hδ hδ1 a ha hA
  let Δ := Metric.closedBall (0 : ℂ) 1
  let D := (univ : Set ℝ) ×ˢ Δ
  let I := Icc (0 : ℝ) 1
  let mI := (volume : Measure ℝ).restrict I
  let mΔ := (volume : Measure ℂ).restrict Δ
  let mT := (volume : Measure ℝ).restrict J
  let mY := endBaseVolume K ν e
  let _ : SFinite mY := by dsimp [mY, endBaseVolume]; infer_instance
  let q := G.tori.q i
  let qM := D.piecewise q (fun _ => q (0,0))
  have hD : MeasurableSet D := MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet
  have hnorm (z : ℂ) : z ∈ Δ ↔ ‖z‖ ≤ 1 := by
    simp only [Δ, Metric.mem_closedBall, dist_zero_right]
  have hq : ContinuousOn q D := fun x hx =>
    (G.tori.smooth_at i x.1 x.2 ((hnorm x.2).mp hx.2)).continuousAt.continuousWithinAt
  have hqM : Measurable qM := hq.measurable_piecewise continuousOn_const hD
  have hqEq (s : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) : qM (s,z) = q (s,z) := by
    have hmem : (s,z) ∈ D := ⟨mem_univ _,(hnorm z).mpr hz⟩
    exact piecewise_eq_of_mem D _ _ hmem
  let ff := f ∘ pt
  have hff : Measurable ff := hf.comp hPt.measurable
  let k : (ℝ × ℂ) × ℝ → ℝ≥0∞ := fun x =>
    ENNReal.ofReal |a x.1| * ff (x.1.1,qM (a x.1 * x.2,x.1.2))
  have hk : Measurable k := by
    have ha' : Measurable (fun x : (ℝ × ℂ) × ℝ => a x.1) := ha.comp measurable_fst
    have hAbs : Measurable (fun x : (ℝ × ℂ) × ℝ => |a x.1|) := by
      simpa only [Real.norm_eq_abs] using ha'.norm
    have hνa := ENNReal.measurable_ofReal.comp hAbs
    have hm := (ha'.mul measurable_snd).prodMk (measurable_snd.comp measurable_fst)
    exact hνa.mul (hff.comp ((measurable_fst.comp measurable_fst).prodMk (hqM.comp hm)))
  let L : ℝ × ℂ → ℝ≥0∞ := fun x => ∫⁻ s, k (x,s) ∂mI
  have hL : Measurable L := hk.lintegral_prod_right'
  refine ⟨L,hL,?_,?_⟩
  · intro t z hz
    change (∫⁻ s, k ((t,z),s) ∂mI) = _
    exact lintegral_congr (fun s => by
      simp only [k, ff, comp_apply, hqEq _ _ hz]
      rfl)
  intro p hp
  have hAt (t : ℝ) (z : ℂ) (hz : z ∈ Δ) :
      L (t,z) ^ p ≤ ∫⁻ s, ff (t,q (s,z)) ^ p ∂mI := by
    let fz (s : ℝ) := ff (t,qM (s,z))
    have hfz : Measurable fz :=
      hff.comp (measurable_const.prodMk (hqM.comp (measurable_id.prodMk measurable_const)))
    have hper (s : ℝ) : fz (s+1) = fz s := by
      simp only [fz, hqEq _ _ ((hnorm _).mp hz)]
      exact congrArg (fun x => ff (t,x)) (G.tori.periodic i s z ((hnorm _).mp hz))
    have ha' := hA (t,z) ((hnorm _).mp hz)
    have hab : a (t,z) ∈ Icc (-1 : ℝ) 1 := ⟨(neg_le_neg hδ1).trans ha'.1,ha'.2⟩
    have hbound := every_variable_signed_clock_has_its_one_full_period_energy_bound fz hfz hper
      (a (t,z)) hab p hp
    change L (t,z) ^ p ≤ (∫⁻ s, fz s ^ p ∂mI) at hbound
    simpa only [fz, hqEq _ _ ((hnorm _).mp hz)] using hbound
  have hpow : Measurable (fun x : ℝ × Y => ff x ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp hff
  have hInner (t : ℝ) : (∫⁻ z, L (t,z) ^ p ∂mΔ) ≤
      ENNReal.ofReal (C i) * (∫⁻ y, ff (t,y) ^ p ∂mY) := by
    have hAE : ∀ᵐ z ∂mΔ, L (t,z) ^ p ≤ ∫⁻ s, ff (t,q (s,z)) ^ p ∂mI :=
      (ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono (fun z hz => hAt t z hz)
    exact (lintegral_mono_ae hAE).trans (hmass i (fun y => ff (t,y) ^ p)
      (ENNReal.continuous_rpow_const.measurable.comp (hff.comp measurable_prodMk_left)))
  calc
    _ ≤ ∫⁻ t, ENNReal.ofReal (C i) * (∫⁻ y, ff (t,y) ^ p ∂mY) ∂mT := lintegral_mono hInner
    _ = ENNReal.ofReal (C i) * (∫⁻ x : ℝ × Y, ff x ^ p ∂μ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod _ hpow.aemeasurable]
    _ = ENNReal.ofReal (C i) * ∫⁻ q in W, f q ^ p ∂S.measure := by
      exact congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal (C i) * x)
        (hPt.lintegral_comp (f := fun q => f q ^ p)
          (ENNReal.continuous_rpow_const.measurable.comp hf))

end KnotHolonomy.ProofExecution20261113.OriginalSignedPrefixMassHasItsActualWholeTimeCurvatureEnergy
