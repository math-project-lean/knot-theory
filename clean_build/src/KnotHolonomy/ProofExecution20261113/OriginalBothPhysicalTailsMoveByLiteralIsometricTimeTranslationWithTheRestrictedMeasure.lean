import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndGivenRegionsMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndPlateausLocalizeTheNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotComplement
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalASDRegularSourcePRO002NativeEndGivenRegionsMeasure
open OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime
open private actual_plateau_and_full_axis_lift from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualEndPlateausLocalizeTheNativeConnection
set_option maxHeartbeats 420000000
set_option maxRecDepth 121000

namespace KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalTailsMoveByLiteralIsometricTimeTranslationWithTheRestrictedMeasure

universe u

open KnotHolonomy.Dots.Development.SphereIntegration
open private actual_end_point_off_surface_iff from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy

private abbrev TimeRay := ↥(Set.Ioi (1 : ℝ))

private abbrev rayLaw := (volume : Measure ℝ).comap (Subtype.val : TimeRay → ℝ)

private def advance (a : ℝ) (ha : 0 ≤ a) (s : TimeRay) : TimeRay :=
  ⟨s.val + a, lt_of_lt_of_le s.property (le_add_of_nonneg_right ha)⟩

private theorem ray_translation (a : ℝ) (ha : 0 ≤ a) :
    MeasurePreserving (advance a ha) rayLaw
      (rayLaw.restrict {s : TimeRay | 1 + a < s.val}) := by
  have hval : MeasurableEmbedding (Subtype.val : TimeRay → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have hadd := measurePreserving_add_right (volume : Measure ℝ) a
  have hstep : Measurable (advance a ha) :=
    (hadd.measurable.comp hval.measurable).subtype_mk
  have hfull : rayLaw.map Subtype.val = (volume : Measure ℝ).restrict (Ioi 1) :=
    map_comap_subtype_coe measurableSet_Ioi _
  have hpre : (fun r : ℝ => r + a) ⁻¹' Ioi (1 + a) = Ioi 1 := by
    ext r
    change 1 + a < r + a ↔ 1 < r
    constructor <;> intro ht <;> linarith
  have hsub : Ioi (1 + a) ⊆ Ioi (1 : ℝ) :=
    Ioi_subset_Ioi (le_add_of_nonneg_right ha)
  refine ⟨hstep, hval.map_injective ?_⟩
  change (rayLaw.map (advance a ha)).map Subtype.val =
    (rayLaw.restrict (Subtype.val ⁻¹' Ioi (1 + a))).map Subtype.val
  rw [Measure.map_map hval.measurable hstep, ← hval.restrict_map, hfull,
    Measure.restrict_restrict_of_subset hsub]
  change rayLaw.map ((fun r : ℝ => r + a) ∘ Subtype.val) = _
  rw [← Measure.map_map hadd.measurable hval.measurable, hfull, ← hpre,
    ← Measure.restrict_map hadd.measurable measurableSet_Ioi, hadd.map_eq]

private theorem transport_cylinder {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (base : Measure X) [SFinite base] (μ : Measure Y) (U T : Set Y)
    (_hT : MeasurableSet T) (hsub : T ⊆ U)
    (j : X × TimeRay → Y) (hj : MeasurableEmbedding j)
    (hvol : (base.prod rayLaw).map j = μ.restrict U)
    (a : ℝ) (ha : 0 ≤ a)
    (hcoord : ∀ p, j p ∈ T ↔ 1 + a < p.2.val)
    (push : Y → Y) (hp : Measurable push)
    (hmove : ∀ p, push (j p) = j (p.1, advance a ha p.2)) :
    MeasurePreserving push (μ.restrict U) (μ.restrict T) := by
  let : SigmaFinite rayLaw :=
    SigmaFinite.of_map rayLaw measurable_subtype_coe.aemeasurable (by
      rw [map_comap_subtype_coe measurableSet_Ioi]
      infer_instance)
  let cut := {s : TimeRay | 1 + a < s.val}
  have hpre : j ⁻¹' T = (univ : Set X) ×ˢ cut := by
    ext p
    exact ⟨fun h => ⟨mem_univ _, (hcoord p).mp h⟩, fun h => (hcoord p).mpr h.2⟩
  have hstep := ray_translation a ha
  let F : X × TimeRay → X × TimeRay := Prod.map id (advance a ha)
  have hF : Measurable F := measurable_id.prodMap hstep.measurable
  have hprod : (base.prod rayLaw).map F = (base.prod rayLaw).restrict (j ⁻¹' T) := by
    unfold F
    rw [← Measure.map_prod_map base rayLaw measurable_id hstep.measurable,
      Measure.map_id, hstep.map_eq, hpre, ← Measure.prod_restrict, Measure.restrict_univ]
  have heq : push ∘ j = j ∘ F := funext hmove
  refine ⟨hp, ?_⟩
  rw [← hvol, Measure.map_map hp hj.measurable, heq,
    ← Measure.map_map hj.measurable hF, hprod, ← hj.restrict_map, hvol,
    Measure.restrict_restrict_of_subset hsub]

private theorem restrict_transport {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {U T A B : Set Y} {push : Y → Y}
    (hp : MeasurePreserving push (μ.restrict U) (μ.restrict T))
    (hA : A ⊆ U) (hB : B ⊆ T) (hm : MeasurableSet B)
    (heq : ∀ q ∈ U, push q ∈ B ↔ q ∈ A) :
    MeasurePreserving push (μ.restrict A) (μ.restrict B) := by
  have hinter : push ⁻¹' B ∩ U = A := by
    ext q
    exact ⟨fun h => (heq q h.2).mp h.1, fun h => ⟨(heq q (hA h)).mpr h, hA h⟩⟩
  refine ⟨hp.measurable, ?_⟩
  rw [← Measure.restrict_restrict_of_subset hB, ← hp.map_eq,
    Measure.restrict_map hp.measurable hm, Measure.restrict_restrict (hp.measurable hm), hinter]

theorem the_same_open_end_translates_onto_its_actual_tail_and_preserves_the_measure_of_each_moving_strip :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let μ := S.measure
    let h := fun p : P => actualCompletedHeight disk p.val
    let g := S.metricData.metric
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    S.GeometryConditions →
    (∀ e, IsOpen (U e) ∧
      (∀ q, q ∈ U e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : Emap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) ∧
      (∃ z : UnitS3 × Completion.PositiveTime, Emap e z ∉ Set.range (Completion.surfaceMap disk)) ∧
      (∀ t l : ℕ, MeasurableSet (W e t l))) ∧
    ∀ e, ∃ χ : P → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ ∧ tsupport χ ⊆ U e ∧ (∀ q ∈ W e 3 1, χ q = 1) ∧
      ∀ (t : ℕ), 3 ≤ t →
        let a := ((t - 3 : ℕ) : ℝ)
        let ha : 0 ≤ a := Nat.cast_nonneg _
        ∃ f : OpenPartialHomeomorph P P,
          f.source = U e ∧ f.target = {q | q ∈ U e ∧ 1 + a < h q} ∧
          MapsTo f (U e) (U e) ∧
          ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source ∧
          ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target ∧
          (∀ q ∈ U e, ∀ (u v : TangentSpace (𝓡 4) q),
            g.tensor q u v =
              g.tensor (f q) (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q u)
                (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q v)) ∧
          (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
            ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
              (f (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) ∧
          (∀ q ∈ U e, h (f q) = h q + a) ∧
          (let push : P → P := by classical exact (U e).piecewise f id
           MeasurePreserving push (μ.restrict (U e)) (μ.restrict f.target) ∧
           ∀ l : ℕ, l ≤ 1 → W e 3 l ⊆ U e ∧ W e t l ⊆ f.target ∧
             (∀ q ∈ U e, f q ∈ W e t l ↔ q ∈ W e 3 l) ∧
             MeasurePreserving push (μ.restrict (W e 3 l)) (μ.restrict (W e t l))) := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro μ h g Emap U W hGeom
  have hh : Continuous h := (actualCompletedHeight_continuous disk).comp continuous_subtype_val
  have rangeOpen (e : Bool) : IsOpen {p : P | p.val ∈ Set.range (Emap e)} := by
    have emb : Topology.IsOpenEmbedding (Emap e) := by
      cases e
      · exact G.innerOpenEnd_openEmbedding
      · exact G.outerOpenEnd_openEmbedding
    exact emb.isOpen_range.preimage continuous_subtype_val
  have hopen (e : Bool) : IsOpen (U e) :=
    (rangeOpen e).inter (isOpen_lt continuous_const hh)
  have hW (e : Bool) (t l : ℕ) : MeasurableSet (W e t l) :=
    (rangeOpen e).measurableSet.inter (measurableSet_Ico.preimage hh.measurable)
  have read (e : Bool) (z : UnitS3 × Completion.PositiveTime)
      (hz : Emap e z ∉ Set.range (Completion.surfaceMap disk)) :
      h (ASDGeometry.endPoint G e z hz) = z.2.val :=
    actualCompletedHeight_openEnd disk e z
  have hreg (e : Bool) (q : P) :
      q ∈ U e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : Emap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q := by
    constructor
    · rintro ⟨⟨z,hz⟩,ht⟩
      have hn : Emap e z ∉ Set.range (Completion.surfaceMap disk) := by
        rw [hz]
        exact q.property
      have he : ASDGeometry.endPoint G e z hn = q := Subtype.ext hz
      refine ⟨z,hn,?_,he⟩
      rwa [← read e z hn, he]
    · rintro ⟨z,hz,ht,rfl⟩
      exact ⟨⟨z,rfl⟩, by rw [read e z hz]; exact ht⟩
  have hex (e : Bool) : ∃ z : UnitS3 × Completion.PositiveTime,
      Emap e z ∉ Set.range (Completion.surfaceMap disk) := by
    let x := Classical.choice (complement_nonempty (ASDGeometry.endKnot (K := K) e))
    let z : UnitS3 × Completion.PositiveTime := (x.val, ⟨2, by change (0 : ℝ) < 2; norm_num⟩)
    exact ⟨z, (actual_end_point_off_surface_iff G e z).mpr x.property⟩
  refine ⟨fun e => ⟨hopen e, hreg e, hex e, hW e⟩, ?_⟩
  obtain ⟨cyl,hcyl,hread,hmeasure⟩ :=
    same_given_original_end_regions_have_their_actual_product_measure_and_coefficient_Lp_norms.{u,0}
      S hGeom U (fun _ => h) hopen hreg (fun e z hz _ => read e z hz)
  intro e
  have bands := actual_plateau_and_full_axis_lift S hGeom
  let w := Classical.choose bands.2
  have hw := (Classical.choose_spec bands.2).1
  let L (m : ℕ) := {q : P | q.val ∈ Emap e ''
    {z : UnitS3 × Completion.PositiveTime |
      z.2.val ∈ Icc ((21 / 16 : ℝ) + m) (51 / 16 + m)}}
  have closedL (m : ℕ) : IsClosed (L m) :=
    (bands.1 e m).1.isClosed.preimage continuous_subtype_val
  have subL (m : ℕ) : L m ⊆ U e := by
    rintro q ⟨z,hz,he⟩
    refine ⟨⟨z,he⟩, ?_⟩
    change 1 < actualCompletedHeight disk q.val
    rw [← he, actualCompletedHeight_openEnd disk e z]
    have hlo : 21 / 16 + (m : ℝ) ≤ z.2.val := hz.1
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let v (m : ℕ) : P → ℝ := fun q => 1 - w e m q.val
  let χ : P → ℝ := fun q => 1 - v 0 q * v 1 q * v 2 q
  have hv (m : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (v m) :=
    contMDiff_const.sub ((hw e m).1.comp
      (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)))
  have hχ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ :=
    contMDiff_const.sub (((hv 0).mul (hv 1)).mul (hv 2))
  have hsupp : tsupport χ ⊆ U e := by
    refine Subset.trans (closure_minimal (s := Function.support χ)
      ?_ (((closedL 0).union (closedL 1)).union (closedL 2))) ?_
    · intro q hq
      by_contra hn
      have vanish (m : ℕ) (hm : q ∉ L m) : v m q = 1 := by
        unfold v
        rw [show w e m q.val = 0 from (hw e m).2.2.2.2.2.2 q.val hm, sub_zero]
      exact hq (by
        unfold χ
        rw [vanish 0 (fun hx => hn (.inl (.inl hx))),
          vanish 1 (fun hx => hn (.inl (.inr hx))), vanish 2 (fun hx => hn (.inr hx))]
        norm_num)
    · exact union_subset (union_subset (subL 0) (subL 1)) (subL 2)
  have hone : ∀ q ∈ W e 3 1, χ q = 1 := by
    rintro q ⟨⟨z,he⟩,hl,hr⟩
    have ht : h q = z.2.val :=
      (congrArg (actualCompletedHeight disk) he).symm.trans (actualCompletedHeight_openEnd disk e z)
    rw [ht] at hl hr
    norm_num at hl hr
    have zero (m : ℕ) (hm : 3 / 2 + (m : ℝ) ≤ z.2.val ∧ z.2.val ≤ 3 + m) :
        v m q = 0 := by
      have hq := (bands.1 e m).2.2.1 (show q.val ∈ Emap e '' {y : UnitS3 × Completion.PositiveTime |
        y.2.val ∈ Icc ((3 / 2 : ℝ) + m) (3 + m)} from ⟨z,hm,he⟩)
      unfold v
      rw [show w e m q.val = 1 from (hw e m).2.2.2.2.2.1 q.val hq, sub_self]
    unfold χ
    by_cases h3 : z.2.val ≤ 3
    · simp [zero 0 (by constructor <;> norm_num <;> linarith)]
    by_cases h4 : z.2.val ≤ 4
    · simp [zero 1 (by constructor <;> norm_num <;> linarith)]
    · simp [zero 2 (by constructor <;> norm_num <;> linarith)]
  refine ⟨χ,hχ,hsupp,hone,?_⟩
  intro t ht a ha
  obtain ⟨z₀,hz₀⟩ := hex e
  let hf := same_original_raw_end_smooth_tensor_time_pullback_supplies_all_native_jets
    S hGeom e (U e) (hopen e) (hreg e) z₀ hz₀ a ha
  let f := Classical.choose hf
  have hF := Classical.choose_spec hf
  have law (z : UnitS3 × Completion.PositiveTime) (hs : 1 < z.2.val)
      (hz : Emap e z ∉ Set.range (Completion.surfaceMap disk)) :
      (f (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z) :=
    congrArg Subtype.val (hF.2.2.2.2.2.1 z hs hz)
  have time (q : P) (hq : q ∈ U e) : h (f q) = h q + a := by
    obtain ⟨z,hz,hs,rfl⟩ := (hreg e q).mp hq
    rw [read e z hz]
    change actualCompletedHeight disk (f _).val = _
    rw [law z hs hz, actualCompletedHeight_openEnd]
    rfl
  have target : f.target = {q | q ∈ U e ∧ 1 + a < h q} := by
    ext q
    constructor
    · intro hq
      have hp : f.symm q ∈ U e := by
        rw [← show f.source = U e from hF.1]
        exact f.map_target hq
      have htime := time _ hp
      rw [f.right_inv hq] at htime
      have hmem := hF.2.1 hp
      rw [f.right_inv hq] at hmem
      exact ⟨hmem, by rw [htime]; linarith [show 1 < h (f.symm q) from hp.2]⟩
    · rintro ⟨hq,hs⟩
      obtain ⟨z,hz,_,rfl⟩ := (hreg e q).mp hq
      rw [read e z hz] at hs
      have hb : 1 < z.2.val - a := by linarith
      let y : UnitS3 × Completion.PositiveTime :=
        (z.1, ⟨z.2.val - a, lt_trans zero_lt_one hb⟩)
      have hy : Emap e y ∉ Set.range (Completion.surfaceMap disk) :=
        (actual_end_point_off_surface_iff G e y).mpr ((actual_end_point_off_surface_iff G e z).mp hz)
      have hy' : ASDGeometry.endPoint G e y hy ∈ f.source := by
        rw [show f.source = U e from hF.1]
        exact (hreg e _).mpr ⟨y,hy,hb,rfl⟩
      have step : originalCylinderTimeShift a ha y = z :=
        Prod.ext rfl (Subtype.ext (sub_add_cancel _ _))
      have eq : f (ASDGeometry.endPoint G e y hy) = ASDGeometry.endPoint G e z hz := by
        apply Subtype.ext
        rw [law y hb hy, step]
        rfl
      rw [← eq]
      exact f.map_source hy'
  refine ⟨f,hF.1,target,hF.2.1,hF.2.2.1,hF.2.2.2.1,hF.2.2.2.2.1,law,time,?_⟩
  intro push
  have hpush : Measurable push := by
    have hcont : ContinuousOn f (U e) := by
      rw [← show f.source = U e from hF.1]
      exact f.continuousOn
    exact hcont.measurable_piecewise continuous_id.continuousOn (hopen e).measurableSet
  have onU (q : P) (hq : q ∈ U e) : push q = f q := Set.piecewise_eq_of_mem _ _ _ hq
  have sub : f.target ⊆ U e := by
    rw [target]
    exact fun _ hq => hq.1
  let X := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e)
  let base := patchedConeMeasure (ASDGeometry.endKnot (K := K) e) (ν : ℝ)
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hGeom.metric.1
  let : IsFiniteMeasure base := patchedConeMeasure_isFinite (ASDGeometry.endKnot (K := K) e) hν
  let j : X × TimeRay → P := fun p => (cyl e p).val
  have htar (p : X × TimeRay) : j p ∈ f.target ↔ 1 + a < p.2.val := by
    rw [target]
    change (j p ∈ U e ∧ 1 + a < h (j p)) ↔ _
    rw [show h (j p) = p.2.val from hread e p]
    exact and_iff_right (cyl e p).property
  have hmove (p : X × TimeRay) : push (j p) = j (p.1, advance a ha p.2) := by
    rw [onU (j p) (cyl e p).property]
    let z : UnitS3 × Completion.PositiveTime :=
      (p.1.val, ⟨p.2.val, lt_trans (show (0 : ℝ) < 1 by norm_num) (show 1 < p.2.val from p.2.property)⟩)
    have hz : Emap e z ∉ Set.range (Completion.surfaceMap disk) :=
      (actual_end_point_off_surface_iff G e z).mpr p.1.property
    have he : j p = ASDGeometry.endPoint G e z hz := Subtype.ext (hcyl e p)
    apply Subtype.ext
    rw [he, law z p.2.property hz]
    exact (hcyl e (p.1, advance a ha p.2)).symm
  have hp := transport_cylinder base μ (U e) f.target f.open_target.measurableSet sub
    j (hmeasure e).1 (hmeasure e).2.1 a ha htar push hpush hmove
  refine ⟨hp, ?_⟩
  intro l hl
  have ha' : a = (t : ℝ) - 3 := by
    unfold a
    rw [Nat.cast_sub ht, Nat.cast_ofNat]
  have hlow : ((t-l : ℕ) : ℝ) = ((3-l : ℕ) : ℝ) + a := by
    rw [Nat.cast_sub (show l ≤ t by omega), Nat.cast_sub (show l ≤ 3 by omega),
      Nat.cast_ofNat, ha']
    ring
  have hhigh : ((t+l+1 : ℕ) : ℝ) = ((3+l+1 : ℕ) : ℝ) + a := by
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, ha']
    ring
  have hbase : 1 < ((3-l : ℕ) : ℝ) := by exact_mod_cast (show 1 < 3-l by omega)
  have hA : W e 3 l ⊆ U e := fun _ hq => ⟨hq.1, lt_of_lt_of_le hbase hq.2.1⟩
  have hB : W e t l ⊆ f.target := by
    rw [target]
    intro q hq
    have hm : ((t-l : ℕ) : ℝ) ≤ h q := hq.2.1
    rw [hlow] at hm
    exact ⟨⟨hq.1,by linarith⟩,by linarith⟩
  have iffW (q : P) (hq : q ∈ U e) : f q ∈ W e t l ↔ q ∈ W e 3 l := by
    have hq' : f q ∈ U e := hF.2.1 hq
    have htm : h (f q) = h q + a := time q hq
    constructor
    · rintro ⟨_,lo,hi⟩
      rw [hlow, htm] at lo
      rw [hhigh, htm] at hi
      exact ⟨hq.1, by linarith only [lo], by linarith only [hi]⟩
    · rintro ⟨_,lo,hi⟩
      refine ⟨hq'.1, ?_, ?_⟩
      · rw [hlow, htm]
        linarith only [lo]
      · rw [hhigh, htm]
        linarith only [hi]
  refine ⟨hA,hB,iffW,restrict_transport hp hA hB (hW e t l) ?_⟩
  intro q hq
  rw [onU q hq]
  exact iffW q hq

end KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalTailsMoveByLiteralIsometricTimeTranslationWithTheRestrictedMeasure
