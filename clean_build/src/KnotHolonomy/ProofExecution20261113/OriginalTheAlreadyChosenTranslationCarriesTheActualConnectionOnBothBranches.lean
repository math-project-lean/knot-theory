import KnotHolonomy.ProofExecution20261113.OriginalBothRampScalesVanishForEveryChoiceOfTheLateShift

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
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

open OriginalAWholePhysicalConnectionReturnsFromEitherFarEndToOneFixedThickStrip
open private enlarged_slab_in_tail control_shifted_norm from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameLastRampBlocksHaveSmallFullJetsAtEveryShift
open private all_three_limits from
  KnotHolonomy.ProofExecution20261113.OriginalBothRampScalesVanishForEveryChoiceOfTheLateShift

namespace KnotHolonomy.ProofExecution20261113.OriginalTheAlreadyChosenTranslationCarriesTheActualConnectionOnBothBranches

universe u

private theorem pullback_on_same_germ
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    ∀ (e : Bool) (f g : P → P) (A : ASDAdjoint.CovariantTensor E 1) (q : P),
      f =ᶠ[𝓝 q] g →
      originalActualAdjointTensorPullback E J e f A q =
        originalActualAdjointTensorPullback E J e g A q := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P e f g A q he
  apply ContinuousMultilinearMap.ext
  intro v
  have hd := he.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  rewrite [original_actual_adjoint_tensor_pullback_full_value,
    original_actual_adjoint_tensor_pullback_full_value, hd, he.eq_of_nhds]
  rfl

private theorem equal_on_height_end
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool) :
    let P := ASDGeometry.Complement G
    let Emap := ASDGeometry.openEndMap (d := disk) e
    ∀ (f g : P → P),
      (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
        ∀ hz : Emap z ∉ Set.range (Completion.surfaceMap disk),
          (f (ASDGeometry.endPoint G e z hz)).val =
            (g (ASDGeometry.endPoint G e z hz)).val) →
      Set.EqOn f g {q : P | q.val ∈ Set.range Emap ∧ 1 < actualCompletedHeight disk q.val} := by
  intro P Emap f g he q hq
  obtain ⟨⟨z, heq⟩, ht⟩ := hq
  change ASDGeometry.openEndMap (d := disk) e z = q.val at heq
  rw [← heq, actualCompletedHeight_openEnd disk e z] at ht
  have hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk) := by
    rw [heq]
    exact q.property
  have hpoint : ASDGeometry.endPoint G e z hz = q := Subtype.ext heq
  rw [← hpoint]
  exact Subtype.ext (he z ht hz)

theorem the_already_chosen_translation_carries_the_actual_connection_on_both_branches :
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
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    let F := fun (x : S.Configuration) (p : P) => ∑ j, ‖x.val j p‖ ^ 2
    0 < ν → S.GeometryConditions → Measured S →
    ∀ (x : ℕ → S.Configuration) (A : ℕ → H), (∀ n, Phys (x n) (A n)) →
    let L := fun n : ℕ => n + 1
    ∀ N : ℕ → ℕ,
    (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) →
    (∀ n, (∫ p in {p : P | ((N n - L n - 4 : ℕ) : ℝ) ≤ h p}, F (x n) p ∂μ) ≤ (1/4 : ℝ)^n) →
    ∀ (e : Bool) (d t : ℕ → ℕ), StrictMono d → (∀ n, 3 ≤ t n) →
    ∀ f : ℕ → OpenPartialHomeomorph P P,
      (∀ n, (f n).source = U e ∧
        ∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f n (ASDGeometry.endPoint G e z hz)).val =
              Emap e (originalCylinderTimeShift ((t n - 3 : ℕ) : ℝ) (Nat.cast_nonneg _) z)) →
      ∃ (y : ℕ → S.Configuration) (B : ℕ → H),
        (∀ n, Phys (y n) (B n) ∧
          ∀ p ∈ mid e, B n p = originalActualAdjointTensorPullback E J e (f n) (A (d n)) p) ∧
        ((∀ n, N (d n) - L (d n) - 3 ≤ t n) →
          Tendsto (fun n => (L (d n) : ℝ) • (y n).val) atTop (𝓝 0)) := by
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
  intro μ k H Phys h Emap U mid F hν hGeom hMeasured x A hx L
    N hN htail e d t hd ht f hf
  let W := fun m : ℕ =>
    {p : P | p.val ∈ Set.range (Emap e) ∧ ((m-1 : ℕ) : ℝ) ≤ h p ∧ h p < ((m+1+1 : ℕ) : ℝ)}
  obtain ⟨D, hD, translate⟩ :=
    the_actual_height_translation_returns_every_connection_on_a_neighborhood_of_the_full_closed_unit_slab_with_all_jets
      S hν hGeom hMeasured
  have move (n : ℕ) :
      ∃ (y : S.Configuration) (B : H), Phys y B ∧
        (∀ p ∈ mid e, B p = originalActualAdjointTensorPullback E J e (f n) (A (d n)) p) ∧
        ‖y.val‖ ^ 2 ≤ D * (∫ p in W (t n), F (x (d n)) p ∂μ) := by
    obtain ⟨Φ, _, _, _, _, _, hlaw, _, _, transport⟩ := translate e (t n) (ht n)
    obtain ⟨y, B, hy, hpull, _, _, hnorm⟩ :=
      transport (x (d n)) (A (d n)) (hx (d n))
    have hsame : Set.EqOn Φ (f n) (U e) :=
      equal_on_height_end G e Φ (f n) fun z hz hz' =>
        (hlaw z hz hz').trans ((hf n).2 z hz hz').symm
    have hopen : IsOpen (U e) := (hf n).1 ▸ (f n).open_source
    refine ⟨y, B, hy, ?_, hnorm⟩
    intro p hp
    have he : (Φ : P → P) =ᶠ[𝓝 p] (f n : P → P) :=
      Filter.mem_of_superset (hopen.mem_nhds hp.1) fun _ hq => hsame hq
    exact (hpull p hp).trans (pullback_on_same_germ E J e Φ (f n) (A (d n)) p he)
  choose y B hB using move
  refine ⟨y, B, fun n => ⟨(hB n).1, (hB n).2.1⟩, ?_⟩
  intro hlate
  have hsq (n : ℕ) : ‖(y n).val‖ ^ 2 ≤ D * (1/4 : ℝ)^(d n) := by
    have hint (j : Fin (k+1)) :
        Integrable (fun p : P => ‖(x (d n)).val j p‖ ^ 2) μ :=
      (Lp.memLp ((x (d n)).val j)).norm.integrable_sq
    have energy : Integrable (F (x (d n))) μ :=
      integrable_finsetSum Finset.univ (fun j _ => hint j)
    have hpos : ∀ᵐ p ∂μ, 0 ≤ F (x (d n)) p :=
      Eventually.of_forall fun p =>
        Finset.sum_nonneg fun j _ => sq_nonneg ‖(x (d n)).val j p‖
    obtain ⟨_, hWT⟩ :=
      enlarged_slab_in_tail (h := h) (W := W (t n))
        (hN (d n)) (hlate n) (fun _ hp => hp.2.1)
    exact control_shifted_norm energy hpos hWT hD (htail (d n)) (hB n).2.2
  exact (all_three_limits d hd.id_le (fun n => (y n).val) D hD hsq).2.1

private theorem checkedExpected :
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
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    let F := fun (x : S.Configuration) (p : P) => ∑ j, ‖x.val j p‖ ^ 2
    0 < ν → S.GeometryConditions → Measured S →
    ∀ (x : ℕ → S.Configuration) (A : ℕ → H), (∀ n, Phys (x n) (A n)) →
    let L := fun n : ℕ => n + 1
    ∀ N : ℕ → ℕ,
    (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) →
    (∀ n, (∫ p in {p : P | ((N n - L n - 4 : ℕ) : ℝ) ≤ h p}, F (x n) p ∂μ) ≤ (1/4 : ℝ)^n) →
    ∀ (e : Bool) (d t : ℕ → ℕ), StrictMono d → (∀ n, 3 ≤ t n) →
    ∀ f : ℕ → OpenPartialHomeomorph P P,
      (∀ n, (f n).source = U e ∧
        ∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f n (ASDGeometry.endPoint G e z hz)).val =
              Emap e (originalCylinderTimeShift ((t n - 3 : ℕ) : ℝ) (Nat.cast_nonneg _) z)) →
      ∃ (y : ℕ → S.Configuration) (B : ℕ → H),
        (∀ n, Phys (y n) (B n) ∧
          ∀ p ∈ mid e, B n p = originalActualAdjointTensorPullback E J e (f n) (A (d n)) p) ∧
        ((∀ n, N (d n) - L (d n) - 3 ≤ t n) →
          Tendsto (fun n => (L (d n) : ℝ) • (y n).val) atTop (𝓝 0)) := the_already_chosen_translation_carries_the_actual_connection_on_both_branches.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheAlreadyChosenTranslationCarriesTheActualConnectionOnBothBranches
