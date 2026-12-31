import KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalTailsMoveByLiteralIsometricTimeTranslationWithTheRestrictedMeasure
import KnotHolonomy.ProofExecution20261113.OriginalTheSameSmoothShiftPassesToTheFullPhysicalConnectionWithAllTranslatedJets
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
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDFiniteCompactAdjointPartitionGivesSameSobolevAdmission
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftConstructsTheSupportedNativeValue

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
open OriginalBothPhysicalTailsMoveByLiteralIsometricTimeTranslationWithTheRestrictedMeasure OriginalTheSameSmoothShiftPassesToTheFullPhysicalConnectionWithAllTranslatedJets
set_option maxHeartbeats 670000000
set_option maxRecDepth 137000

namespace KnotHolonomy.ProofExecution20261113.OriginalAWholePhysicalConnectionReturnsFromEitherFarEndToOneFixedThickStrip

universe u

private theorem move_ae {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {U V : Set P} {push : P → P} (hp : MeasurePreserving push (μ.restrict U) (μ.restrict V))
    {R : P → Prop} (hr : ∀ᵐ p ∂μ, R p) : ∀ᵐ q ∂μ.restrict U, R (push q) :=
  hp.quasiMeasurePreserving.ae (ae_restrict_of_ae hr)

private theorem moved_integral {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {U V : Set P} {push : P → P} (hp : MeasurePreserving push (μ.restrict U) (μ.restrict V))
    {F H : P → ℝ} (hF : Integrable F μ) (hH : ∀ᵐ q ∂μ.restrict U, H q = F (push q)) :
    (∫ q in U, H q ∂μ) = ∫ p in V, F p ∂μ := by
  have hm : AEStronglyMeasurable F ((μ.restrict U).map push) := by
    rw [hp.map_eq]
    exact hF.integrableOn.aestronglyMeasurable
  calc
    _ = ∫ q in U, F (push q) ∂μ := integral_congr_ae hH
    _ = ∫ p, F p ∂((μ.restrict U).map push) := (integral_map hp.measurable.aemeasurable hm).symm
    _ = _ := by rw [hp.map_eq]

private theorem intervals (t : ℕ) (ht : 3 ≤ t) :
    (∀ r : ℝ, 5/2 < r → r < 129/32 →
      r + ((t-3 : ℕ) : ℝ) ∈
        Ioo (23/16 + ((t-2 : ℕ) : ℝ)) (49/16 + ((t-2 : ℕ) : ℝ))) ∧
    Ioo ((5/4 : ℝ) + ((t-2 : ℕ) : ℝ)) (13/4 + ((t-2 : ℕ) : ℝ)) ⊆
      Ico ((t-1 : ℕ) : ℝ) ((t+1+1 : ℕ) : ℝ) := by
  have h₂ : 2 ≤ t := by omega
  have h₁ : 1 ≤ t := by omega
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub ht, Nat.cast_sub h₂,
    Nat.cast_sub h₁, Nat.cast_ofNat]
  constructor
  · intro r hl hr
    constructor <;> linarith
  · rintro r ⟨hl,hr⟩
    constructor <;> linarith

theorem the_actual_height_translation_returns_every_connection_on_a_neighborhood_of_the_full_closed_unit_slab_with_all_jets :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    let F := fun (x : S.Configuration) (p : P) => ∑ j, ‖x.val j p‖ ^ 2
    0 < ν → S.GeometryConditions → Measured S →
    ∃ D : ℝ, 0 < D ∧ ∀ e : Bool, ∀ t : ℕ, 3 ≤ t →
      let a := ((t - 3 : ℕ) : ℝ)
      let ha : 0 ≤ a := Nat.cast_nonneg _
      ∃ f : OpenPartialHomeomorph P P,
        f.source = U e ∧ f.target = {q | q ∈ U e ∧ 1 + a < h q} ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target ∧
        (∀ q ∈ U e, ∀ (u v : TangentSpace (𝓡 4) q),
          S.metricData.metric.tensor q u v =
            S.metricData.metric.tensor (f q)
              (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q u)
              (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q v)) ∧
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) ∧
        (∀ q ∈ U e, h (f q) = h q + a) ∧
        (let push : P → P := by classical exact (U e).piecewise f id
         MeasurePreserving push (μ.restrict (U e)) (μ.restrict f.target) ∧
         ∀ l : ℕ, l ≤ 1 →
           MeasurePreserving push (μ.restrict (W e 3 l)) (μ.restrict (W e t l))) ∧
        ∀ (x : S.Configuration) (A : H), Phys x A →
          ∃ (y : S.Configuration) (B : H), Phys y B ∧
            (∀ p ∈ mid e, B p = originalActualAdjointTensorPullback E J e f A p) ∧
            (∀ j : Fin (k+1),
              (∀ᵐ q ∂μ.restrict (mid e), ‖y.val j q‖ = ‖x.val j (f q)‖) ∧
              (∀ᵐ q ∂μ, q ∉ W e 3 1 → y.val j q = 0)) ∧
            (∫ p in W e 3 0, F y p ∂μ) = (∫ p in W e t 0, F x p ∂μ) ∧
            ‖y.val‖ ^ 2 ≤ D * (∫ p in W e t 1, F x p ∂μ) := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ k H Phys h Emap W U mid F hν hGeom hMeasured
  obtain ⟨regions,moves⟩ :=
    the_same_open_end_translates_onto_its_actual_tail_and_preserves_the_measure_of_each_moving_strip
      S hGeom
  obtain ⟨cover,η,hη,operators⟩ :=
    the_actual_end_plateau_multiplies_the_same_rank_one_native_connection_with_local_energy
      S hGeom U (fun e => (regions e).1) (fun e => (regions e).2.1)
      (fun e => (regions e).2.2.1)
      (fun a => (hMeasured.1 a).1) (fun a => (hMeasured.1 a).2.2.2)
  let X := originalNativeSobolevSubmodule S 1 k
  have hX := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k
  obtain ⟨C,Cut,hC,control⟩ := operators k X hX
  have hint (z : S.Configuration) (j : Fin (k+1)) :
      Integrable (fun p : P => ‖z.val j p‖ ^ 2) μ :=
    (Lp.memLp (z.val j)).norm.integrable_sq
  have energy (z : S.Configuration) : Integrable (F z) μ :=
    integrable_finsetSum Finset.univ (fun j _ => hint z j)
  have hsum (z : S.Configuration) (L : Set P) :
      (∫ p in L, F z p ∂μ) = ∑ j, ∫ p in L, ‖z.val j p‖ ^ 2 ∂μ :=
    integral_finsetSum Finset.univ (fun j _ => (hint z j).integrableOn (s := L))
  have nonneg (z : S.Configuration) : ∀ᵐ p ∂μ, 0 ≤ F z p :=
    Eventually.of_forall fun p => Finset.sum_nonneg fun j _ => sq_nonneg ‖z.val j p‖
  refine ⟨C ^ 2, pow_pos hC _, ?_⟩
  intro e t ht a ha
  obtain ⟨hopen,hreg,_,hW⟩ := regions e
  obtain ⟨χ,hχ,hsupp,hχone,translates⟩ := moves e
  obtain ⟨f,hsource,htarget,hmap,hsmooth,hinv,hmetric,hlaw,htime,hpush,strips⟩ :=
    translates t ht
  let push : P → P := (U e).piecewise f id
  have onU (q : P) (hq : q ∈ U e) : push q = f q := Set.piecewise_eq_of_mem _ _ _ hq
  have hfull : MeasurePreserving push (μ.restrict (U e)) (μ.restrict f.target) := hpush
  have hband (l : ℕ) (hl : l ≤ 1) :
      MeasurePreserving push (μ.restrict (W e 3 l)) (μ.restrict (W e t l)) :=
    (strips l hl).2.2.2
  refine ⟨f,hsource,htarget,hsmooth,hinv,hmetric,hlaw,htime,⟨hfull,hband⟩,?_⟩
  have midU : mid e ⊆ U e := fun _ hq => hq.1
  have hmid : MeasurableSet (mid e) := by
    have hh : Continuous h := (actualCompletedHeight_continuous disk).comp continuous_subtype_val
    exact hopen.measurableSet.inter (measurableSet_Ioo.preimage hh.measurable)
  have midStrip : mid e ⊆ W e 3 1 := by
    rintro q ⟨hq,hl,hr⟩
    exact ⟨hq.1, by norm_num; linarith, by norm_num; linarith⟩
  have unitMid : W e 3 0 ⊆ mid e := by
    intro q hq
    have hl : (((3-0 : ℕ)) : ℝ) ≤ h q := hq.2.1
    have hr : h q < ((3+0+1 : ℕ) : ℝ) := hq.2.2
    norm_num at hl hr
    exact ⟨(strips 0 (by decide)).1 hq, by linarith, by linarith⟩
  let m := t-2
  let Bwin := Emap e '' {z : UnitS3 × Completion.PositiveTime |
    z.2.val ∈ Ioo ((5/4 : ℝ) + m) (13/4 + m)}
  let Kwin := Emap e '' {z : UnitS3 × Completion.PositiveTime |
    z.2.val ∈ Icc ((21/16 : ℝ) + m) (51/16 + m)}
  let Twin := Emap e '' {z : UnitS3 × Completion.PositiveTime |
    z.2.val ∈ Ioo ((23/16 : ℝ) + m) (49/16 + m)}
  let T := {p : P | p.val ∈ Twin}
  obtain ⟨_,hopenT,_,_,hKB⟩ := cover e m
  have hT : MeasurableSet T := (show IsOpen T from hopenT.preimage continuous_subtype_val).measurableSet
  have lands (q : P) (hq : q ∈ mid e) : f q ∈ T := by
    have hq' : f q ∈ U e := hmap (midU hq)
    obtain ⟨z,hz⟩ := hq'.1
    have hread : h (f q) = z.2.val :=
      (congrArg (actualCompletedHeight disk) hz).symm.trans (actualCompletedHeight_openEnd disk e z)
    refine ⟨z, ?_, hz⟩
    have he : h (f q) = h q + a := htime q (midU hq)
    change z.2.val ∈ Ioo ((23/16 : ℝ) + m) (49/16 + m)
    rw [← hread, he]
    exact (intervals t ht).1 _ hq.2.1 hq.2.2
  have larger : {p : P | p.val ∈ Bwin} ⊆ W e t 1 := by
    rintro p ⟨z,hz,he⟩
    have hread : h p = z.2.val :=
      (congrArg (actualCompletedHeight disk) he).symm.trans (actualCompletedHeight_openEnd disk e z)
    have hin := (intervals t ht).2 hz
    exact ⟨⟨z,he⟩,by rw [hread]; exact hin.1,by rw [hread]; exact hin.2⟩
  have outside (p : P) (hp : p ∉ W e t 1) : p.val ∉ Kwin :=
    fun hk => hp (larger (hKB hk))
  obtain ⟨_,_,_,_,_,hone,hzero⟩ := hη e m
  have compat (q : P) (hq : q ∈ U e) : χ q = 1 ∨ η e m (f q).val = 0 := by
    by_cases hq' : q ∈ W e 3 1
    · exact Or.inl (hχone q hq')
    · exact Or.inr (hzero _ (outside _ (fun hmem => hq' (((strips 1 le_rfl).2.2.1 q hq).mp hmem))))
  intro x A hx
  let u : X := ⟨x.val,x.property⟩
  let v : S.Configuration := ⟨(Cut e m u).val,(Cut e m u).property⟩
  let Av : H := fun q => η e m q.val • A q
  obtain ⟨_,vanish,agree,bound,_,physical⟩ := (control e m).2 u
  have hv : Phys v Av := physical (fun _ => 1) A hx
  let Core := ASDDomains.OrbifoldCore E J S.atlas S.metricData.metric μ
    S.reference.val.val S.nativeAdjoint 1 k
  let jet := ASDDomains.jetMap E J S.atlas S.metricData.metric μ
    S.reference.val.val S.nativeAdjoint 1 k
  have approx : ∃ R : ℕ → Core, Tendsto (fun n => jet (R n)) atTop (𝓝 v.val) ∧
      ∀ n, ∀ q ∈ U e, χ q = 1 ∨ (R n).val.val (f q) = 0 := by
    have hu : u.val ∈ closure (Set.range jet) := x.property
    obtain ⟨seq,hseq⟩ := mem_closure_iff_seq_limit.mp hu
    choose b hb using hseq.1
    have hjet : Tendsto (fun n => jet (b n)) atTop (𝓝 u.val) :=
      hseq.2.congr (fun n => (hb n).symm)
    have mem (n : ℕ) : jet (b n) ∈ X := by
      change jet (b n) ∈ closure (Set.range jet)
      exact subset_closure (show jet (b n) ∈ Set.range jet from ⟨b n,rfl⟩)
    let z (n : ℕ) : X := ⟨jet (b n),mem n⟩
    have hz : Tendsto z atTop (𝓝 u) := tendsto_subtype_rng.mpr hjet
    have hcut : Tendsto (fun n => (Cut e m (z n)).val) atTop (𝓝 v.val) :=
      tendsto_subtype_rng.mp (((Cut e m).continuous.tendsto u).comp hz)
    have images (n : ℕ) : ∃ r : Core,
        r.val.val = (fun q : P => η e m q.val • (b n).val.val q) ∧
        (Cut e m (z n)).val = jet r :=
      ((control e m).2 (z n)).2.2.2.2.1 (b n) rfl
    choose R hR using images
    refine ⟨R, hcut.congr (fun n => (hR n).2), ?_⟩
    intro n q hq
    rcases compat q hq with hOne | hZero
    · exact Or.inl hOne
    · right
      rw [(hR n).1]
      change η e m (f q).val • (b n).val.val (f q) = 0
      rw [hZero]
      exact zero_smul ℝ ((b n).val.val (f q))
  have hpAux : ∀ g : P → P, push = g →
      MeasurePreserving g (μ.restrict (U e)) (μ.restrict f.target) := by
    rintro _ rfl
    exact hfull
  obtain ⟨y,hy,hnorm,hjets⟩ :=
    every_limit_of_supported_cores_has_the_actual_shifted_tensor_and_the_same_norm_of_each_physical_jet
      S hν hGeom hMeasured e (U e) hopen hreg a ha f hsource hmap hsmooth hinv hmetric hlaw
        (by
          refine hpAux _ ?_
          funext p
          unfold push
          by_cases hp : p ∈ U e
          · simp only [Set.piecewise, ite_eq_left hp]
          · simp only [Set.piecewise, ite_eq_right hp])
          χ hχ hsupp v Av hv approx
  let B : H := fun q => χ q • originalActualAdjointTensorPullback E J e f Av q
  have pointwise (p : P) (hp : p ∈ mid e) :
      B p = originalActualAdjointTensorPullback E J e f A p := by
    have same : Av (f p) = A (f p) := by
      change η e m (f p).val • A (f p) = A (f p)
      rw [hone _ (lands p hp)]
      exact one_smul ℝ (A (f p))
    unfold B
    rw [hχone p (midStrip hp)]
    refine (one_smul ℝ (originalActualAdjointTensorPullback E J e f Av p)).trans ?_
    apply ContinuousMultilinearMap.ext
    intro w
    rw [original_actual_adjoint_tensor_pullback_full_value,
      original_actual_adjoint_tensor_pullback_full_value, same]
  have midJet (j : Fin (k+1)) :
      ∀ᵐ q ∂μ.restrict (mid e), ‖y.val j q‖ = ‖x.val j (f q)‖ := by
    have hagree : ∀ᵐ p ∂μ, p ∈ T → v.val j p = x.val j p :=
      (ae_restrict_iff' hT).mp (agree j)
    have hcut := move_ae hfull hagree
    have same : ∀ᵐ q ∂μ.restrict (U e), q ∈ mid e → ‖y.val j q‖ = ‖x.val j (f q)‖ := by
      filter_upwards [hcut,(hjets j).1] with q hq hjet hqm
      rw [onU q (midU hqm)] at hq
      exact hjet.trans (congrArg norm (hq (lands q hqm)))
    filter_upwards [ae_mono (Measure.restrict_mono midU le_rfl) same,
      ae_restrict_mem hmid] with q hq hqm
    exact hq hqm
  have offJet (j : Fin (k+1)) : ∀ᵐ q ∂μ, q ∉ W e 3 1 → y.val j q = 0 := by
    have hvzero : ∀ᵐ p ∂μ, p ∉ W e t 1 → v.val j p = 0 :=
      (vanish j).mono fun p hvp hp => hvp (outside p hp)
    have moved : ∀ᵐ q ∂μ.restrict (U e), q ∉ W e 3 1 → y.val j q = 0 := by
      filter_upwards [move_ae hfull hvzero,(hjets j).1,ae_restrict_mem hopen.measurableSet]
        with q hvq heq hq hn
      have hnot : f q ∉ W e t 1 := fun he => hn (((strips 1 le_rfl).2.2.1 q hq).mp he)
      rw [onU q hq] at hvq
      apply norm_eq_zero.mp
      rw [heq, hvq hnot, norm_zero]
    filter_upwards [(ae_restrict_iff' hopen.measurableSet).mp moved,(hjets j).2]
      with q hm ho hn
    by_cases hq : q ∈ U e
    · exact hm hq hn
    · exact ho hq
  refine ⟨y,B,hy,pointwise,fun j => ⟨midJet j,offJet j⟩,?_,?_⟩
  · refine moved_integral (hband 0 (by decide)) (energy x) ?_
    have all : ∀ᵐ q ∂μ.restrict (mid e), ∀ j : Fin (k+1),
        ‖y.val j q‖ = ‖x.val j (f q)‖ := ae_all_iff.mpr midJet
    filter_upwards [ae_mono (Measure.restrict_mono unitMid le_rfl) all,
      ae_restrict_mem (hW 3 0)] with q hq hunit
    rw [onU q (midU (unitMid hunit))]
    exact Finset.sum_congr rfl (fun j _ => congrArg (fun r : ℝ => r ^ 2) (hq j))
  · have localEnergy : ‖v.val‖ ^ 2 ≤ C ^ 2 * ∫ p in {p : P | p.val ∈ Bwin}, F x p ∂μ := by
      rw [hsum]
      exact bound
    have contraction : ‖y.val‖ ^ 2 ≤ ‖v.val‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm _
    exact contraction.trans (localEnergy.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (energy x).integrableOn (ae_restrict_of_ae (nonneg x))
        (Eventually.of_forall fun _ hp => larger hp)) (sq_nonneg C)))

end KnotHolonomy.ProofExecution20261113.OriginalAWholePhysicalConnectionReturnsFromEitherFarEndToOneFixedThickStrip
