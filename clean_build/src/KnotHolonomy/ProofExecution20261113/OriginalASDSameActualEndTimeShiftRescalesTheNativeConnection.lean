import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAxisEndAnchorCarriesH2AndHigherNativeInputs

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameActualEndTimeShiftRescalesTheNativeConnection

universe u

set_option linter.style.haveILetI false in
theorem the_same_original_end_shift_rescales_the_actual_pulled_back_normalized_connection :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
    ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      ∀ (e : Bool) (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P),
        (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
          (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
          f (ASDGeometry.endPoint G e z hz) =
            ASDGeometry.endPoint G e (originalCylinderTimeShift a ha z)
              (original_actual_end_time_shift_preserves_complement G e z hz a ha)) →
        let κ := @ite ℝ (reducible e) (Classical.propDecidable _) (-(S.delta e)) 0;
        let c := Real.exp (κ * a);
        0 < c ∧ c ≤ 1 ∧
        (∀ q ∈ region e,
          f q ∈ region e ∧ readTime e (f q) = readTime e q + a ∧
          S.weight (f q) = c * S.weight q ∧
          (S.weight (f q))⁻¹ = Real.exp (-κ * a) * (S.weight q)⁻¹) ∧
        ∀ (s : Completion.Surface disk),
          let C := S.atlas.charts s;
          let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
          let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
          ∀ (w : Model 4 → ℝ), (∀ z : Off, w z.val = S.weight (pc z)) →
            ∀ (z : Off), pc z ∈ region e →
              0 < c * w z.val ∧ c * w z.val ≤ 1 ∧ S.weight (f (pc z)) = c * w z.val ∧
              ∀ (A : ASDAdjoint.CovariantTensor E 1)
                (v : Fin 1 → TangentSpace (𝓡 4) (pc z)),
                let normalized := fun q : P => (S.weight q)⁻¹ • A q;
                C.fiberIsometry z (originalActualAdjointTensorPullback E J e f A (pc z) v) =
                  (c * w z.val) • C.fiberIsometry z
                    (originalActualAdjointTensorPullback E J e f normalized (pc z) v) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩




  intro E J g Dref μ ad endMap hGeom reducible hRegular region readTime hRegion hTime
    e a ha f hForward κ c
  have hReg : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E S.atlas reducible S.delta S.weight := hRegular
  have hEnd : KnotHolonomy.FullContracts20261013.ASDDomains.EndRescalingCondition
      (G := G) reducible S.delta S.weight := hReg.1
  have hPos := hEnd.2.1
  have hDelta := hEnd.2.2.1
  have hWeight := hEnd.2.2.2
  have hκ : κ ≤ 0 := by
    by_cases hr : reducible e
    · dsimp only [κ]
      rw [if_pos hr]
      exact neg_nonpos.mpr (hDelta e hr).le
    · dsimp only [κ]
      simp [hr]
  have hc : 0 < c := Real.exp_pos _
  have hcTop : c ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hκ ha)
  have hOneWeight (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
      (hz : endMap e z ∉ range (Completion.surfaceMap disk)) :
      S.weight (ASDGeometry.endPoint G e z hz) = Real.exp (κ * z.2.val) := by
    rw [hWeight e z ht hz]
    by_cases hr : reducible e <;> simp [κ, hr]
  have hAll (q : P) (hq : q ∈ region e) :
      f q ∈ region e ∧ readTime e (f q) = readTime e q + a ∧
        S.weight (f q) = c * S.weight q ∧
        (S.weight (f q))⁻¹ = Real.exp (-κ * a) * (S.weight q)⁻¹ := by
    obtain ⟨z, hz, ht, rfl⟩ := (hRegion e q).mp hq
    let z' := originalCylinderTimeShift a ha z
    let hz' := original_actual_end_time_shift_preserves_complement G e z hz a ha
    have hTimeValue : z'.2.val = z.2.val + a := rfl
    have ht' : 1 < z'.2.val := by rw [hTimeValue]; linarith
    rw [hForward z ht hz]
    refine ⟨(hRegion e _).mpr ⟨z', hz', ht', rfl⟩, ?_, ?_, ?_⟩
    · calc
        readTime e (ASDGeometry.endPoint G e z' hz') = z'.2.val := hTime e z' hz' ht'
        _ = z.2.val + a := hTimeValue
        _ = readTime e (ASDGeometry.endPoint G e z hz) + a :=
          congrArg (fun t : ℝ => t + a) (hTime e z hz ht).symm
    · rw [hOneWeight z' ht' hz', hOneWeight z ht hz, hTimeValue, mul_add, Real.exp_add]
      exact mul_comm _ _
    · rw [hOneWeight z' ht' hz', hOneWeight z ht hz, hTimeValue,
        ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]
      congr 1
      ring
  refine ⟨hc, hcTop, hAll, ?_⟩
  intro s C Off pc w hw z hEndZ
  have hEq : S.weight (f (pc z)) = c * w z.val := by
    rw [hw z]
    exact (hAll (pc z) hEndZ).2.2.1
  refine ⟨hEq ▸ (hPos (f (pc z))).1, hEq ▸ (hPos (f (pc z))).2, hEq, ?_⟩
  intro A v normalized
  have hMove : originalActualAdjointTensorPullback E J e f normalized (pc z) v =
      (S.weight (f (pc z)))⁻¹ • originalActualAdjointTensorPullback E J e f A (pc z) v := by
    simp only [original_actual_adjoint_tensor_pullback_full_value, normalized, _root_.smul_apply,
      ← original_actual_adjoint_end_coefficient_linear_full_value, map_smul]
  rw [hMove, map_smul, smul_smul, ← hEq, mul_inv_cancel₀ (hPos (f (pc z))).1.ne', one_smul]

end KnotHolonomy.ProofExecution20261113.OriginalASDSameActualEndTimeShiftRescalesTheNativeConnection
