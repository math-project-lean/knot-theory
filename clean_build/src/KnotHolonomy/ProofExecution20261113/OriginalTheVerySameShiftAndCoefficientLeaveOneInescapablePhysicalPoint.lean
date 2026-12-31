import KnotHolonomy.ProofExecution20261113.OriginalARescaledInteriorUnitReachesTheSameFixedPointWindowWithAllPhysicalJets
import KnotHolonomy.ProofExecution20261113.OriginalTheSameBadPointExcludesEvenOneFurtherLocalJetLimit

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
open OriginalARescaledInteriorUnitReachesTheSameFixedPointWindowWithAllPhysicalJets
open OriginalTheSameBadPointExcludesEvenOneFurtherLocalJetLimit

namespace KnotHolonomy.ProofExecution20261113.OriginalTheVerySameShiftAndCoefficientLeaveOneInescapablePhysicalPoint

universe u

theorem the_very_same_shift_and_coefficient_leave_one_inescapable_physical_point :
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
    ∀ e : Bool, ∀ (t : ℕ → ℕ) (c : ℕ → ℝ) (x : ℕ → S.Configuration) (A : ℕ → H),
      (∀ n, 3 ≤ t n ∧ 0 < c n ∧ Phys (x n) (A n)) →
      Tendsto (fun n => (c n)^2 * (∫ p in W e (t n) 0, F (x n) p ∂μ)) atTop atTop →
      ∃ (f : ℕ → OpenPartialHomeomorph P P) (y : ℕ → S.Configuration) (B : ℕ → H),
        (∀ n : ℕ,
        let a := ((t n - 3 : ℕ) : ℝ)
        let ha : 0 ≤ a := Nat.cast_nonneg _
        (f n).source = U e ∧ (f n).target = {q | q ∈ U e ∧ 1 + a < h q} ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n).symm (f n).target ∧
        (∀ q ∈ U e, ∀ (u v : TangentSpace (𝓡 4) q),
          S.metricData.metric.tensor q u v =
            S.metricData.metric.tensor (f n q)
              (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q u)
              (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q v)) ∧
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f n (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) ∧
        (∀ q ∈ U e, h (f n q) = h q + a) ∧
        (let push : P → P := by classical exact (U e).piecewise (f n) id
         MeasurePreserving push (μ.restrict (U e)) (μ.restrict (f n).target) ∧
         ∀ l : ℕ, l ≤ 1 →
           MeasurePreserving push (μ.restrict (W e 3 l)) (μ.restrict (W e (t n) l))) ∧
        Phys (y n) (B n) ∧
        (∀ p ∈ mid e, B n p =
          c n • originalActualAdjointTensorPullback E J e (f n) (A n) p) ∧
        (∀ j : Fin (k+1), ∀ᵐ q ∂μ.restrict (mid e),
          ‖(y n).val j q‖ = c n * ‖(x n).val j (f n q)‖) ∧
        (∫ p in W e 3 0, F (y n) p ∂μ) =
          (c n)^2 * (∫ p in W e (t n) 0, F (x n) p ∂μ) ∧
        (∀ p ∈ mid e, (t n : ℝ) - 1/2 < h (f n p) ∧
          h (f n p) < (t n : ℝ) + 1 + 1/32) ∧
        (∀ b : ℕ, t n < b → ∀ p ∈ mid e, h (f n p) < (b : ℝ) + 1/8)) ∧
        ∃ (x₀ : Completion.Ambient disk) (σ : ℕ → ℕ),
        x₀ ∈ Set.range (Emap e) ∧ actualCompletedHeight disk x₀ ∈ Set.Icc 3 4 ∧
        StrictMono σ ∧
        ∀ τ : ℕ → ℕ, StrictMono τ →
          ∀ Z : Set (Completion.Ambient disk), x₀ ∈ interior Z →
            ¬ (∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
              N ≤ m → N ≤ n →
              eLpNorm (fun p => (y (σ (τ m))).val j p - (y (σ (τ n))).val j p)
                2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε) := by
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
  intro μ k H Phys h Emap W U mid F hν hGeom hMeasured e t c x A hx hdiv
  obtain ⟨f, y, B, hmove⟩ :=
    a_rescaled_interior_unit_reaches_the_same_fixed_point_window_with_all_physical_jets
      S hν hGeom hMeasured e t c x A hx
  refine ⟨f, y, B, hmove, ?_⟩
  have hmass (n : ℕ) :
      (∫ p in W e 3 0, F (y n) p ∂μ) =
        (c n)^2 * (∫ p in W e (t n) 0, F (x n) p ∂μ) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcenter, _, _⟩ := hmove n
    exact hcenter
  have hd : Tendsto (fun n => ∫ p in W e 3 0, F (y n) p ∂μ) atTop atTop := by
    exact hdiv.congr' (Eventually.of_forall fun n => (hmass n).symm)
  exact the_same_bad_point_excludes_even_one_further_local_jet_limit S hGeom hMeasured e y hd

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
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    let F := fun (x : S.Configuration) (p : P) => ∑ j, ‖x.val j p‖ ^ 2
    0 < ν → S.GeometryConditions → Measured S →
    ∀ e : Bool, ∀ (t : ℕ → ℕ) (c : ℕ → ℝ) (x : ℕ → S.Configuration) (A : ℕ → H),
      (∀ n, 3 ≤ t n ∧ 0 < c n ∧ Phys (x n) (A n)) →
      Tendsto (fun n => (c n)^2 * (∫ p in W e (t n) 0, F (x n) p ∂μ)) atTop atTop →
      ∃ (f : ℕ → OpenPartialHomeomorph P P) (y : ℕ → S.Configuration) (B : ℕ → H),
        (∀ n : ℕ,
        let a := ((t n - 3 : ℕ) : ℝ)
        let ha : 0 ≤ a := Nat.cast_nonneg _
        (f n).source = U e ∧ (f n).target = {q | q ∈ U e ∧ 1 + a < h q} ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n).symm (f n).target ∧
        (∀ q ∈ U e, ∀ (u v : TangentSpace (𝓡 4) q),
          S.metricData.metric.tensor q u v =
            S.metricData.metric.tensor (f n q)
              (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q u)
              (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q v)) ∧
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f n (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) ∧
        (∀ q ∈ U e, h (f n q) = h q + a) ∧
        (let push : P → P := by classical exact (U e).piecewise (f n) id
         MeasurePreserving push (μ.restrict (U e)) (μ.restrict (f n).target) ∧
         ∀ l : ℕ, l ≤ 1 →
           MeasurePreserving push (μ.restrict (W e 3 l)) (μ.restrict (W e (t n) l))) ∧
        Phys (y n) (B n) ∧
        (∀ p ∈ mid e, B n p =
          c n • originalActualAdjointTensorPullback E J e (f n) (A n) p) ∧
        (∀ j : Fin (k+1), ∀ᵐ q ∂μ.restrict (mid e),
          ‖(y n).val j q‖ = c n * ‖(x n).val j (f n q)‖) ∧
        (∫ p in W e 3 0, F (y n) p ∂μ) =
          (c n)^2 * (∫ p in W e (t n) 0, F (x n) p ∂μ) ∧
        (∀ p ∈ mid e, (t n : ℝ) - 1/2 < h (f n p) ∧
          h (f n p) < (t n : ℝ) + 1 + 1/32) ∧
        (∀ b : ℕ, t n < b → ∀ p ∈ mid e, h (f n p) < (b : ℝ) + 1/8)) ∧
        ∃ (x₀ : Completion.Ambient disk) (σ : ℕ → ℕ),
        x₀ ∈ Set.range (Emap e) ∧ actualCompletedHeight disk x₀ ∈ Set.Icc 3 4 ∧
        StrictMono σ ∧
        ∀ τ : ℕ → ℕ, StrictMono τ →
          ∀ Z : Set (Completion.Ambient disk), x₀ ∈ interior Z →
            ¬ (∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
              N ≤ m → N ≤ n →
              eLpNorm (fun p => (y (σ (τ m))).val j p - (y (σ (τ n))).val j p)
                2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε) := the_very_same_shift_and_coefficient_leave_one_inescapable_physical_point.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheVerySameShiftAndCoefficientLeaveOneInescapablePhysicalPoint
