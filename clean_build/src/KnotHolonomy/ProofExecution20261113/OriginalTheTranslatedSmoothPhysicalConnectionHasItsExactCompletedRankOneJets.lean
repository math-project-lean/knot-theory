import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDFiniteCompactAdjointPartitionGivesSameSobolevAdmission
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftConstructsTheSupportedNativeValue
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
open OriginalASDFiniteCompactAdjointPartitionGivesSameSobolevAdmission
open private actual_smooth_step_is_weak smooth_coefficient_locallyL2 from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private weighted_jets_zero_on_open from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftConstructsTheSupportedNativeValue
open private native_end_weighted_jet_norm_eq_of_isometric_tests from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualEndPlateausLocalizeTheNativeConnection
set_option maxHeartbeats 470000000
set_option maxRecDepth 131000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTranslatedSmoothPhysicalConnectionHasItsExactCompletedRankOneJets

universe u

private theorem admit_smooth_family :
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
    let ad := ASDAdjoint.AdjointModel
    let g := S.metricData.metric
    let W := fun (T : H) (j : Fin (k+1)) =>
      CovariantSobolev.weightedJet ad g S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) T j.val
    let _Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    0 < ν → S.GeometryConditions → Measured S →
    ∀ R : H, CovariantSobolev.SmoothTensor ad R → (∀ j, MemLp (W R j) 2 μ) →
    ∃ x : S.Configuration, Phys x R ∧ ∀ j : Fin (k+1), ⇑(x.val j) =ᵐ[μ] W R j := by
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
  intro μ k H Phys ad g W Emap hν hS hM R hR hRMem
  let V := ASDAdjoint.Fiber E
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let b := ASDDomains.coefficientBasis
  let Y : CovariantWeakSobolev.WeakJetFamily (n := 4) (V := V) 1 k :=
    fun j => AdjointHigherCovariantJets.smoothJetTensor E J g A D R hR j.val
  have hSmooth (j : Fin (k+1)) : CovariantSobolev.SmoothTensor ad (Y j) :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D R hR j.val
  have hRead (j : Fin (k+1)) :
      CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) (Y j) = W R j := by
    funext q
    apply WithLp.ofLp_injective 2
    funext i
    have hv := AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D R hR j.val q
    exact congrArg (fun x : V q => (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad b q x i.2)
      (congrFun hv (fun l => CovariantSobolev.metricFrame g q (i.1 l)))
  have hWeighted (j : Fin (k+1)) :
      MemLp (CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) (Y j)) 2 μ :=
    (hRead j).symm ▸ hRMem j
  have hWeak (j : Fin k) :
      CovariantWeakSobolev.WeakCovariantDerivative ad g D.val b (Y j.castSucc) (Y j.succ) := by
    change CovariantWeakSobolev.WeakCovariantDerivative ad g D.val b
      (AdjointHigherCovariantJets.smoothJetTensor E J g A D R hR j.val)
      (AdjointHigherCovariantJets.smoothJetTensor E J g A D R hR (j.val + 1))
    rw [AdjointHigherCovariantJets.smoothJetTensor_succ]
    exact actual_smooth_step_is_weak S (Y j.castSucc) (hSmooth j.castSucc)
  let witness : CovariantWeakSobolev.WeakJetWitness (n := 4) (V := V)
      ad g D.val b μ (fun _ => 1) 1 k :=
    ⟨Y, smooth_coefficient_locallyL2 b (Y 0) (hSmooth 0), hWeak, hWeighted⟩
  let v := CovariantWeakSobolev.weakJetLpMap ad g D.val b μ (fun _ => 1) 1 k witness
  have hadmit : S.SobolevAdmissionOutput 1 k (fun _ => 1) :=
    the_same_original_adjoint_core_equals_the_actual_maximal_weak_domain
      S hν hS hM.1 1 k (fun _ => 1)
  have hv : v ∈ ASDDomains.SobolevJetSet E J S.atlas g μ A D 1 k := by
    have he : ASDDomains.SobolevJetSet E J S.atlas g μ A D 1 k =
        CovariantWeakSobolev.MaximalWeakJetSet (V := V) ad g D.val b μ (fun _ => 1) 1 k :=
      hadmit.maximal
    rw [he]
    exact ⟨witness, rfl⟩
  let x : S.Configuration := ⟨v, hv⟩
  have hRep (j : Fin (k+1)) : ⇑(x.val j) =ᵐ[μ] W R j := by
    exact (hWeighted j).coeFn_toLp.trans (Filter.EventuallyEq.of_eq (hRead j))
  refine ⟨x, ?_, hRep⟩
  change (fun q => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) R q) =ᵐ[μ]
    (fun q => (1 : ℝ) • (x.val 0) q)
  filter_upwards [(hWeighted 0).coeFn_toLp] with q hq
  exact hq.symm.trans (one_smul ℝ ((x.val 0) q)).symm

private theorem shifted_jet_values :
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
    let _Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let ad := ASDAdjoint.AdjointModel
    let g := S.metricData.metric
    let W := fun (T : H) (j : Fin (k+1)) =>
      CovariantSobolev.weightedJet ad g S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) T j.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    S.GeometryConditions →
    ∀ (e : Bool) (U : Set P), IsOpen U →
      (∀ q, q ∈ U ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : Emap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      ∀ (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P), f.source = U →
        MapsTo f U U →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
        (∀ q ∈ U, ∀ (u v : TangentSpace (𝓡 4) q),
          g.tensor q u v =
            g.tensor (f q) (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q u)
              (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q v)) →
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) →
        ∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → tsupport χ ⊆ U →
        ∀ T : H, CovariantSobolev.SmoothTensor ad T →
          (∀ q ∈ U, χ q = 1 ∨ T (f q) = 0) →
          let R : H := fun q => χ q • originalActualAdjointTensorPullback E J e f T q
          CovariantSobolev.SmoothTensor ad R ∧
          (∀ q ∈ U, R q = originalActualAdjointTensorPullback E J e f T q) ∧
          (∀ j : Fin (k+1), (∀ q ∈ U, ‖W R j q‖ = ‖W T j (f q)‖) ∧
            (∀ q ∉ U, W R j q = 0)) := by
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
  intro μ k H Phys ad g W Emap hS e U hU hRegion a ha f hSource hMap hf hInv
    hMetric hLaw χ hχ hSupp T hT hCompat R
  have hR : CovariantSobolev.SmoothTensor ad R :=
    original_actual_cutoff_tensor_pullback_is_globally_smooth E J
      e U hU hRegion f hSource hMap hf hInv χ hχ hSupp T hT
  have hOn (q : P) (hq : q ∈ U) :
      R q = originalActualAdjointTensorPullback E J e f T q := by
    let Z : TangentSpace (𝓡 4) q [×1]→L[ℝ] ASDAdjoint.Fiber E q :=
      originalActualAdjointTensorPullback E J e f T q
    change χ q • Z = Z
    rcases hCompat q hq with h | h
    · exact (congrArg (fun c : ℝ => c • Z) h).trans (one_smul ℝ Z)
    · have hZ : Z = 0 := by
        apply ContinuousMultilinearMap.ext
        intro v
        dsimp only [Z]
        simp only [original_actual_adjoint_tensor_pullback_full_value, h,
          zero_apply,
          ← original_actual_adjoint_end_coefficient_linear_full_value, map_zero]
      exact (congrArg (fun t : TangentSpace (𝓡 4) q [×1]→L[ℝ] ASDAdjoint.Fiber E q =>
        χ q • t) hZ).trans ((smul_zero (χ q)).trans hZ.symm)
  have hOff (q : P) (hq : q ∉ tsupport χ) : R q = 0 := by
    have hz : χ q = 0 := image_eq_zero_of_notMem_tsupport hq
    let Z : TangentSpace (𝓡 4) q [×1]→L[ℝ] ASDAdjoint.Fiber E q :=
      originalActualAdjointTensorPullback E J e f T q
    exact (congrArg (fun c : ℝ => c • Z) hz).trans (zero_smul ℝ Z)
  have hJet (i : Fin (k+1)) :
      (∀ q ∈ U, ‖W R i q‖ = ‖W T i (f q)‖) ∧
      (∀ q ∉ U, W R i q = 0) := by
    refine ⟨?_, fun q hq =>
      weighted_jets_zero_on_open g S.nativeAdjoint.val ASDDomains.coefficientBasis R
        (isClosed_tsupport χ).isOpen_compl hOff i.val q (fun h => hq (hSupp h))⟩
    intro q hq
    obtain ⟨z₀, hz₀, ht, rfl⟩ := (hRegion q).mp hq
    let q₀ := ASDGeometry.endPoint G e z₀ hz₀
    have hq₀ : q₀ ∈ U := hq
    let z₁ := originalCylinderTimeShift a ha z₀
    have hVal : (f q₀).val = Emap e z₁ := hLaw z₀ ht hz₀
    have hz₁ : Emap e z₁ ∉ Set.range (Completion.surfaceMap disk) :=
      hVal ▸ (f q₀).property
    let q₁ := ASDGeometry.endPoint G e z₁ hz₁
    have hImage : f q₀ = q₁ := Subtype.ext hVal
    have hNearR : ∀ᶠ y in 𝓝 q₀, R y = originalActualAdjointTensorPullback E J e f T y :=
      Filter.Eventually.mono (hU.mem_nhds hq₀ : ∀ᶠ y in 𝓝 q₀, y ∈ U) hOn
    have hNorm (L₀ L₁ : ASDAdjoint.CovariantTensor S.bundle 1)
        (hL₀ : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel L₀)
        (hL₁ : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel L₁)
        (hNear : ∀ᶠ y in 𝓝 q₀, L₀ y = originalActualAdjointTensorPullback S.bundle S.adjoint e f L₁ y) (j : ℕ) :=
      fun (h : f q₀ = q₁) =>
        native_end_weighted_jet_norm_eq_of_isometric_tests S e j z₀ z₁ hz₀ hz₁
          (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q₀)
          (by
            intro v u
            let L := mfderiv (𝓡 4) (𝓡 4) (f : P → P) q₀
            exact (hMetric q₀ hq₀ v u).trans
              (congrArg (fun y : P => S.metricData.metric.tensor y (L v) (L u)) h))
          L₀ L₁ hL₀ hL₁ (by
            have hMetric' : ∀ q ∈ f.source, ∀ v u : TangentSpace (𝓡 4) q, _ :=
              fun q hq v u => hMetric q (hSource ▸ hq) v u
            have hGerm := original_actual_end_time_map_preserves_all_native_tensor_jet_germs
              S.bundle S.adjoint S.boundary S.reference hS.ends S.nativeAdjoint S.metricData.metric
              e U hU hRegion a ha f hSource hf hInv hMetric'
              (fun z ht hz => Subtype.ext (hLaw z ht hz))
              L₀ L₁ hL₀ hL₁ q₀ hq₀ hNear j
            have hInvC := original_actual_adjoint_end_coefficient_linear_isInvertible S.bundle e z₀ hz₀
            intro v
            let L := mfderiv (𝓡 4) (𝓡 4) (f : P → P) q₀
            have hAt := congrArg (fun y : P => originalActualAdjointEndCoefficient S.bundle e y
              (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val

                L₁ j y (fun i => L (v i)))) h
            have hGermAt : AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
                S.reference.val.val S.nativeAdjoint L₀ hL₀ j q₀ =
              originalActualAdjointTensorPullback S.bundle S.adjoint e f
                (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
                  S.reference.val.val S.nativeAdjoint L₁ hL₁ j) q₀ :=
              Filter.Eventually.self_of_nhds (p := fun y =>
                AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
                  S.reference.val.val S.nativeAdjoint L₀ hL₀ j y =
                originalActualAdjointTensorPullback S.bundle S.adjoint e f
                  (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
                    S.reference.val.val S.nativeAdjoint L₁ hL₁ j) y) hGerm
            have hTransport := (original_actual_tensor_pullback_coefficient_at_vectors
              S.bundle S.adjoint e f
              (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
                S.reference.val.val S.nativeAdjoint L₀ hL₀ j)
              (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
                S.reference.val.val S.nativeAdjoint L₁ hL₁ j)
              q₀ hInvC hGermAt v (fun i => L (v i)) (fun _ => rfl)).symm
            simp only [AdjointHigherCovariantJets.smoothJetTensor_full_value] at hTransport
            exact hTransport.trans hAt)
    exact (hNorm R T hR hT hNearR i.val hImage).trans
      (congrArg (fun y : P => ‖W T i y‖) hImage.symm)
  exact ⟨hR, hOn, hJet⟩

theorem the_pulled_one_form_belongs_to_the_original_native_domain_and_every_actual_slot_has_the_translated_norm :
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
    let ad := ASDAdjoint.AdjointModel
    let g := S.metricData.metric
    let W := fun (T : H) (j : Fin (k+1)) =>
      CovariantSobolev.weightedJet ad g S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) T j.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    0 < ν → S.GeometryConditions → Measured S →
    ∀ (e : Bool) (U : Set P), IsOpen U →
      (∀ q, q ∈ U ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : Emap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      ∀ (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P), f.source = U →
        MapsTo f U U →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
        (∀ q ∈ U, ∀ (u v : TangentSpace (𝓡 4) q),
          g.tensor q u v =
            g.tensor (f q) (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q u)
              (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q v)) →
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) →
        let push : P → P := by classical exact U.piecewise f id
        MeasurePreserving push (μ.restrict U) (μ.restrict f.target) →
        ∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → tsupport χ ⊆ U →
        ∀ T : H, CovariantSobolev.SmoothTensor ad T → (∀ j, MemLp (W T j) 2 μ) →
          (∀ q ∈ U, χ q = 1 ∨ T (f q) = 0) →
          let R : H := fun q => χ q • originalActualAdjointTensorPullback E J e f T q
          CovariantSobolev.SmoothTensor ad R ∧
          (∀ q ∈ U, R q = originalActualAdjointTensorPullback E J e f T q) ∧
          (∀ j : Fin (k+1), (∀ q ∈ U, ‖W R j q‖ = ‖W T j (f q)‖) ∧
            (∀ q ∉ U, W R j q = 0)) ∧
          ∃ x : S.Configuration, Phys x R ∧
            ∀ j : Fin (k+1), (⇑(x.val j) =ᵐ[μ] W R j) ∧
              eLpNorm (x.val j) 2 μ = eLpNorm (W T j) 2 (μ.restrict f.target) := by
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
  intro μ k H Phys ad g W Emap hν hS hM e U hU hRegion a ha f hSource hMap hf hInv
    hMetric hLaw push hPush χ hχ hSupp T hT hMem hCompat R
  obtain ⟨hR, hOn, hJet⟩ := shifted_jet_values S hS e U hU hRegion a ha f hSource
    hMap hf hInv hMetric hLaw χ hχ hSupp T hT hCompat
  refine ⟨hR, hOn, hJet, ?_⟩
  have hMeas (i : Fin (k+1)) : AEStronglyMeasurable (W R i) μ := by
    let F := CovariantSobolev.JetValue (n := 4)
      (r := Module.finrank ℝ ASDAdjoint.AdjointModel) 1 i.val
    let _ : MeasurableSpace F := borel F
    let _ : BorelSpace F := ⟨rfl⟩
    have hread : @Measurable P F (borel P) (borel F) (W R i) :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S (fun q => (hM.1 q).1) (fun q => (hM.1 q).2.2.2)
        1 R hR (fun _ => 1) measurable_const i.val
    exact hread.aestronglyMeasurable
  have hNormEq (i : Fin (k+1)) :
      eLpNorm (W R i) 2 μ = eLpNorm (W T i) 2 (μ.restrict f.target) := by
    have hs : Function.support (W R i) ⊆ U := by
      intro q hq
      exact Classical.byContradiction fun hn => hq ((hJet i).2 q hn)
    have hm : AEStronglyMeasurable (W T i) (μ.restrict f.target) :=
      (hMem i).aestronglyMeasurable.restrict
    calc
      _ = eLpNorm (W R i) 2 (μ.restrict U) :=
        (eLpNorm_restrict_eq_of_support_subset (hMeas i) hs).symm
      _ = eLpNorm (W T i ∘ push) 2 (μ.restrict U) := by
        apply eLpNorm_congr_norm_ae (hMeas i).restrict (hm.comp_measurePreserving hPush)
        filter_upwards [ae_restrict_mem hU.measurableSet] with q hq
        have hp : push q = f q := Set.piecewise_eq_of_mem _ _ _ hq
        rw [Function.comp_apply, hp]
        exact (hJet i).1 q hq
      _ = _ := eLpNorm_comp_measurePreserving hm hPush
  have hRMem (i : Fin (k+1)) : MemLp (W R i) 2 μ := by
    rw [memLp_iff, hNormEq]
    exact ((hMem i).restrict f.target).eLpNorm_lt_top
  obtain ⟨x, hx, hRep⟩ := admit_smooth_family S hν hS hM R hR hRMem
  exact ⟨x, hx, fun j => ⟨hRep j, (eLpNorm_congr_ae (hRep j)).trans (hNormEq j)⟩⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheTranslatedSmoothPhysicalConnectionHasItsExactCompletedRankOneJets
