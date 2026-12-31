import KnotHolonomy.ProofExecution20261113.B2812NativeWeakCSAnalysis
import KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod

noncomputable section
open Set Filter Function MeasureTheory Matrix Metric Manifold DifferentialGeometry.Topology
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration (E4 sphereSurfaceMeasure)
open KnotHolonomy.ProofExecution20261113
open OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree
open OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod
open OriginalNativeWeakSphereGaugeCubicReadsItsActualIntegralDegree
open B2812ActualWeakMixedSphereAlgebra B2812NativeWeakCSAnalysis
open scoped ContDiff Manifold ENNReal NNReal BigOperators Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakNativeSphereHasItsActualMixedChernSimonsDegree
local notation "μ" => (sphereSurfaceMeasure : Measure S3)
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
local instance : CompactSpace S3 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E4) 1)

open private unique_integral_scalar from
  KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereJacobianGivesItsCanonicalIntegralDegree
open private StrongNativeConvergence integral_native_L1 from
  KnotHolonomy.ProofExecution20261113.OriginalNativeWeakSphereGaugeCubicReadsItsActualIntegralDegree

def OriginalSmoothShellConnection (c : E4) (r : ℝ) (O : Set E4) (A : Fin 4 → E4 → Mat) : Prop :=
  IsOpen O ∧ (∀ p : S3, atPhysical c r (p : E4) ∈ O) ∧ ∀ i, ContDiffOn ℝ ∞ (A i) O

def ExpectedWholeB2812 : Prop :=
  ∀ (c : E4) (r : ℝ) (g : E4 → Mat) (D : Fin 3 → S3 → E4),
    0 < r →
    ContinuousOn g ((atPhysical c r) '' (Metric.sphere (0:E4) 1)) →
    (∀ p : S3, g (atPhysical c r (p : E4)) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ i, MemLp (D i) 3 sphereSurfaceMeasure) →
    HasOriginalNativeGaugeRows (fun p => gaugeRead c r g p) D →
    let H := integralSingularHomology 3 S3
    ∃ (f : C(S3,S3)) (G : ℕ → E4 → Mat) (W : ℕ → Set E4) (fₙ : ℕ → C(S3,S3)) (k : ℤ),
      (∀ p : S3, (f p : E4) = gaugeRead c r g p) ∧
      (∀ n, IsOpen (W n) ∧ (∀ p : S3, atPhysical c r (p : E4) ∈ W n) ∧
        ContDiffOn ℝ ∞ (G n) (W n) ∧
        (∀ x ∈ W n, G n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        (∀ p : S3, (fₙ n p : E4) = gaugeRead c r (G n) p) ∧ f.Homotopic (fₙ n)) ∧
      TendstoUniformly (fun (n : ℕ) (p : S3) => gaugeRead c r (G n) p)
        (fun p : S3 => gaugeRead c r g p) atTop ∧
      (∀ i, Tendsto (fun n => eLpNorm
        (fun p : S3 => fderiv ℝ (gaugeRead c r (G n)) (p : E4)
          (OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.X i p) - D i p)
        3 sphereSurfaceMeasure) atTop (𝓝 0)) ∧
      integralSingularHomologyMap 3 f = k • (LinearMap.id : H →ₗ[ℤ] H) ∧
      (∀ j : ℤ, integralSingularHomologyMap 3 f = j • (LinearMap.id : H →ₗ[ℤ] H) → j = k) ∧
      (∀ (O : Set E4) (A : Fin 4 → E4 → Mat), OriginalSmoothShellConnection c r O A →
        let P := weakMixedTangentConnection c r A g D
        let F := weakMixedTangentCurvature c r A g
        let U := nativeConnectionEnvelope P
        let V := nativeCurvatureEnvelope F
        let density := weakMixedCSDensity P F
        (∀ i, MemLp (P i) 3 sphereSurfaceMeasure) ∧ (∀ i j, MemLp (F i j) 2 sphereSurfaceMeasure) ∧
        Integrable density sphereSurfaceMeasure ∧
        Tendsto (fun n => eLpNorm (fun p =>
          ambientConnNativeDensity c r (gaugeAmbient A (G n) (fun x => (G n x).conjTranspose)) p - density p)
          1 sphereSurfaceMeasure) atTop (𝓝 0) ∧
        (∫ p, density p ∂sphereSurfaceMeasure) - ambientConnNativeRead c r A = -(k : ℝ) ∧
        |ambientConnNativeRead c r A - (k : ℝ)| ≤
          (12 * (Real.sqrt (∫ p, U p ^ 2 ∂sphereSurfaceMeasure) *
            Real.sqrt (∫ p, V p ^ 2 ∂sphereSurfaceMeasure)) +
            16 * (∫ p, U p ^ 3 ∂sphereSurfaceMeasure)) / (8 * Real.pi ^ 2)) ∧
      (∀ (O₁ O₂ : Set E4) (A₁ A₂ : Fin 4 → E4 → Mat),
        OriginalSmoothShellConnection c r O₁ A₁ → OriginalSmoothShellConnection c r O₂ A₂ →
        (∫ p, weakMixedCSDensity (weakMixedTangentConnection c r A₂ g D)
          (weakMixedTangentCurvature c r A₂ g) p ∂sphereSurfaceMeasure) -
        (∫ p, weakMixedCSDensity (weakMixedTangentConnection c r A₁ g D)
          (weakMixedTangentCurvature c r A₁ g) p ∂sphereSurfaceMeasure) =
        ambientConnNativeRead c r A₂ - ambientConnNativeRead c r A₁)

/-- On the same original sphere and physical measure, the first-order weak
gauge preserves the exact signed integer shift for every original smooth A.
The same gauge and exact H₃ degree serve both arbitrary input connections. -/
theorem the_same_original_weak_sphere_gauge_has_its_actual_mixed_cs_degree_and_bound :
    ExpectedWholeB2812 := by
  intro c r g D hr hContinuous hSU hD hRow H
  obtain ⟨f,G,W,fₙ,hf,hG,hUniform,hDer,_,_,k,hk,_⟩ :=
    the_same_original_weak_sphere_gauge_cubic_reads_its_actual_negative_degree c r g D
      hr hContinuous hSU hD hRow
  obtain ⟨_,_,q,_,_⟩ :=
    OriginalQuaternionSphereHasCoherentIntegralOrientation.the_original_quaternion_sphere_has_coherent_integral_orientation
  have hUnique (j : ℤ) (hj : integralSingularHomologyMap 3 f = j • (LinearMap.id : H →ₗ[ℤ] H)) :
      j = k := (unique_integral_scalar q j k hk.1).mp hj
  have hForAll : ∀ (O : Set E4) (A : Fin 4 → E4 → Mat), OriginalSmoothShellConnection c r O A →
        let P := weakMixedTangentConnection c r A g D
        let F := weakMixedTangentCurvature c r A g
        let U := nativeConnectionEnvelope P
        let V := nativeCurvatureEnvelope F
        let density := weakMixedCSDensity P F
        (∀ i, MemLp (P i) 3 sphereSurfaceMeasure) ∧ (∀ i j, MemLp (F i j) 2 sphereSurfaceMeasure) ∧
        Integrable density sphereSurfaceMeasure ∧
        Tendsto (fun n => eLpNorm (fun p =>
          ambientConnNativeDensity c r (gaugeAmbient A (G n) (fun x => (G n x).conjTranspose)) p - density p)
          1 sphereSurfaceMeasure) atTop (𝓝 0) ∧
        (∫ p, density p ∂sphereSurfaceMeasure) - ambientConnNativeRead c r A = -(k : ℝ) ∧
        |ambientConnNativeRead c r A - (k : ℝ)| ≤
          (12 * (Real.sqrt (∫ p, U p ^ 2 ∂sphereSurfaceMeasure) *
            Real.sqrt (∫ p, V p ^ 2 ∂sphereSurfaceMeasure)) +
            16 * (∫ p, U p ^ 3 ∂sphereSurfaceMeasure)) / (8 * Real.pi ^ 2) := by
    intro O A hA
    let P := weakMixedTangentConnection c r A g D
    let F := weakMixedTangentCurvature c r A g
    let C := weakMixedCSDensity P F
    let d (n : ℕ) (i : Fin 3) (p : S3) :=
      fderiv ℝ (gaugeRead c r (G n)) (p : E4) (OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.X i p)
    let Cₙ (n : ℕ) :=
      weakMixedCSDensity (weakMixedTangentConnection c r A (G n) (d n)) (weakMixedTangentCurvature c r A (G n))
    have hOn (n : ℕ) (p : S3) : atPhysical c r (p : E4) ∈ O ∩ W n := ⟨hA.2.1 p,(hG n).2.1 p⟩
    have hOO (n : ℕ) : IsOpen (O ∩ W n) := hA.1.inter (hG n).1
    have hsA (n : ℕ) (i : Fin 4) : ContDiffOn ℝ ∞ (A i) (O ∩ W n) := (hA.2.2 i).mono inter_subset_left
    have hsG (n : ℕ) : ContDiffOn ℝ ∞ (G n) (O ∩ W n) := (hG n).2.2.1.mono inter_subset_right
    have hsU (n : ℕ) (p : E4) (hp : p ∈ O ∩ W n) :
        G n p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := (hG n).2.2.2.1 p hp.2
    have hSmooth (n : ℕ) (p : S3) : Cₙ n p =
        ambientConnNativeDensity c r (gaugeAmbient A (G n) (fun x => (G n x).conjTranspose)) p :=
      the_actual_smooth_gauge_density_reads_only_its_true_mixed_weak_rows c r (O ∩ W n) A (G n)
        hr (hOO n) (hOn n) (hsA n) (hsG n) (hsU n) p
    obtain ⟨hPLp,hFLpTop,hIntₙ,hInt,hL1⟩ :=
      the_original_gauge_approximants_have_their_same_weak_mixed_cs_L1_limit c r O A g D G W
        hA.1 hA.2.1 hA.2.2 hContinuous hSU
        (fun n => ⟨(hG n).1,(hG n).2.1,(hG n).2.2.1,(hG n).2.2.2.1⟩) hUniform hD hDer
    have hIₙ (n : ℕ) : (∫ p, Cₙ n p ∂μ) = ambientConnNativeRead c r A - (k : ℝ) := by
      let starG := fun x => (G n x).conjTranspose
      obtain ⟨ff,hff,hffActual,j,hj,_⟩ :=
        the_same_smooth_native_sphere_has_its_actual_signed_integer_cs_period
          c r (O ∩ W n) A (G n) starG hr (hOO n) (hOn n) (hsA n) (hsG n)
          (native_literal_conjTranspose_smooth (hsG n))
          (fun x hx => native_literal_both_unitary_inverses (hsU n x hx)) (hsU n)
      let fc : C(S3,S3) := ⟨ff,hff.continuous⟩
      have hffEq : fc = fₙ n := by
        apply ContinuousMap.ext
        intro p
        apply Subtype.ext
        exact (hffActual p).symm.trans ((hG n).2.2.2.2.1 p).symm
      have hjf : integralSingularHomologyMap 3 f = j • (LinearMap.id : H →ₗ[ℤ] H) := by
        have h := hj.1
        change integralSingularHomologyMap 3 fc = _ at h
        rw [hffEq] at h
        exact (integralSingularHomologyMap_homotopic 3 (hG n).2.2.2.2.2).trans h
      have hjk := hUnique j hjf
      have hShift : ambientConnNativeRead c r (gaugeAmbient A (G n) starG) -
          ambientConnNativeRead c r A = -(j : ℝ) := hj.2.1
      have hb : ambientConnNativeRead c r (gaugeAmbient A (G n) starG) =
          ambientConnNativeRead c r A - (k : ℝ) := by
        rw [hjk] at hShift
        linarith only [hShift]
      exact (integral_congr_ae (Filter.Eventually.of_forall (hSmooth n))).trans hb
    have hConvergence : StrongNativeConvergence 1 Cₙ C := hL1
    have hIntLim := integral_native_L1 (fun n => (memLp_one_iff_integrable).2 (hIntₙ n)) hConvergence
    have hC : (∫ p, C p ∂μ) = ambientConnNativeRead c r A - (k : ℝ) :=
      tendsto_nhds_unique hIntLim (tendsto_const_nhds.congr (fun n => (hIₙ n).symm))
    have hDisplay : Tendsto (fun n => eLpNorm (fun p =>
        ambientConnNativeDensity c r (gaugeAmbient A (G n) (fun x => (G n x).conjTranspose)) p - C p) 1 μ)
        atTop (𝓝 0) := by
      have hEq (n : ℕ) :
          (fun p => ambientConnNativeDensity c r (gaugeAmbient A (G n) (fun x => (G n x).conjTranspose)) p - C p) =
            fun p => Cₙ n p - C p := funext fun p => by rw [hSmooth n p]
      simp only [hEq]
      exact hConvergence
    have lowerAtTwo {V : Type} [NormedAddCommGroup V] (fV : S3 → V)
        (hfV : MemLp fV ∞ μ) : MemLp fV 2 μ :=
      hfV.mono_exponent (show (2 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞) from le_top)
    have hFLp (i j : Fin 3) : MemLp (F i j) 2 μ :=
      lowerAtTwo (V := B2812ActualWeakMixedSphereAlgebra.Mat) (F i j) (hFLpTop i j)
    have hb := the_original_weak_mixed_cs_has_its_physical_L2_L3_bound P F hPLp hFLp hInt
    rw [hC] at hb
    refine ⟨hPLp,hFLp,hInt,hDisplay,?_,hb⟩
    linarith only [hC]
  refine ⟨f,G,W,fₙ,k,hf,hG,hUniform,hDer,hk.1,hUnique,hForAll,?_⟩
  intro O₁ O₂ A₁ A₂ hA₁ hA₂
  have h₁ := (hForAll O₁ A₁ hA₁).2.2.2.2.1
  have h₂ := (hForAll O₂ A₂ hA₂).2.2.2.2.1
  linarith only [h₁,h₂]

#print axioms the_same_original_weak_sphere_gauge_has_its_actual_mixed_cs_degree_and_bound
end KnotHolonomy.ProofExecution20261113.OriginalWeakNativeSphereHasItsActualMixedChernSimonsDegree
