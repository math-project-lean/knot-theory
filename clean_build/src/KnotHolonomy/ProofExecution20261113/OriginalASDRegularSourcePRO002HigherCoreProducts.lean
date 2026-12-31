import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeVanishingJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCliffordRecovery
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CliffordRecoveryOnSupport

open private modelRows from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

noncomputable section
open Set Function MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeVanishingJets
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCliffordRecovery
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CliffordRecoveryOnSupport
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCoreProducts

universe u v w
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)

/-- The unchanged measured scalar/self-dual cutoff rows of an admitted
rank-one core control every bilinear product of the same covector with every
one of that core's actual higher L2 jet slots. The zero-set condition is
supplied by the original physical covariant jets, rather than assumed. -/
theorem same_actual_core_cutoff_rows_supply_every_higher_bilinear_product
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (k : ℕ)
      (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 k),
      let x := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 k b
      ∀ (sign : ASDGeometry.Complement S.completion → ℝ)
        (ξ : ASDGeometry.Complement S.completion → Fin 4 → ℝ)
        (y : ASDGeometry.Complement S.completion → NativeRows),
        AEStronglyMeasurable y S.measure →
        (y =ᵐ[S.measure] fun q => modelRows (sign q) (ξ q) (x 0 q)) →
        ∀ (j : Fin (k + 1)) (Z : Type v) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
          (T : EuclideanSpace ℝ (Fin 4) →L[ℝ]
            CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j →L[ℝ] Z),
          AEStronglyMeasurable (fun q => T (WithLp.toLp 2 (ξ q)) (x j q)) S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro k b x sign ξ y hy hRows j Z _ _ T
  have hZero := same_actual_orbifold_core_slots_vanish_ae_where_the_zero_slot_vanishes
    S hGeom 1 k b
  apply the_same_reconstruction_supplies_products_with_every_existing_row_on_its_support
    S.measure nativeDirectionRecovery (fun q => WithLp.toLp 2 (ξ q))
      (fun q => x 0 q) y (fun q => x j q)
      (Lp.aestronglyMeasurable (x 0)) hy (Lp.aestronglyMeasurable (x j)) ?_ ?_ T
  · filter_upwards [hRows] with q hq
    rw [hq]
    exact the_same_native_cutoff_rows_recover_their_direction_without_orientation_measurability
      (sign q) (ξ q) (x 0 q)
  · filter_upwards [hZero] with q hq
    intro hz
    exact hq hz j

/-- The same finite family of cutoff covectors controls continuous coefficient
expressions acting linearly on any actual higher slot of the admitted core.
This includes finite multilinear coordinate expansions with an additional
measured coefficient field. No original covector is replaced in the result. -/
theorem same_actual_core_cutoff_rows_supply_continuous_coefficients_of_all_directions
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (k : ℕ)
      (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 k),
      let x := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 k b
      ∀ (n : ℕ) (sign : ASDGeometry.Complement S.completion → ℝ)
        (ξ : Fin n → ASDGeometry.Complement S.completion → Fin 4 → ℝ)
        (y : Fin n → ASDGeometry.Complement S.completion → NativeRows),
        (∀ i, AEStronglyMeasurable (y i) S.measure) →
        (∀ i, y i =ᵐ[S.measure] fun q => modelRows (sign q) (ξ i q) (x 0 q)) →
        ∀ (j : Fin (k + 1)) (Z : Type v) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
          (C : Type w) [TopologicalSpace C]
          (c : ASDGeometry.Complement S.completion → C),
          AEStronglyMeasurable c S.measure →
          ∀ (A : C × (Fin n → EuclideanSpace ℝ (Fin 4)) →
              CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j →L[ℝ] Z),
            Continuous A →
            AEStronglyMeasurable
              (fun q => A (c q, fun i => WithLp.toLp 2 (ξ i q)) (x j q)) S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro k b x n sign ξ y hy hRows j Z _ _ C _ c hc A hA
  let x0 : ASDGeometry.Complement S.completion → NativeValue 1 :=
    fun q => x.ofLp (0 : Fin (k + 1)) q
  have hx0 : AEStronglyMeasurable x0 S.measure :=
    Lp.aestronglyMeasurable (x.ofLp (0 : Fin (k + 1)))
  let recovered : ASDGeometry.Complement S.completion →
      Fin n → EuclideanSpace ℝ (Fin 4) :=
    fun q i => (‖x0 q‖ ^ 2)⁻¹ • nativeDirectionRecovery (x0 q) (y i q)
  have hr (i : Fin n) : AEStronglyMeasurable (fun q => recovered q i) S.measure := by
    have hEval : Continuous (fun z :
        (NativeRows →L[ℝ] EuclideanSpace ℝ (Fin 4)) × NativeRows => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (hx0.norm.pow 2).inv₀.smul
      (hEval.comp_aestronglyMeasurable
          ((nativeDirectionRecovery.continuous.comp_aestronglyMeasurable
            hx0).prodMk (hy i)))
  have hrall : AEStronglyMeasurable recovered S.measure :=
    (aemeasurable_pi_iff.mpr (fun i => (hr i).aemeasurable)).aestronglyMeasurable
  have hArec := hA.comp_aestronglyMeasurable (hc.prodMk hrall)
  have hEval : Continuous (fun z :
      (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j →L[ℝ] Z) ×
      CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hp : AEStronglyMeasurable
      (fun q => A (c q, recovered q) (x j q)) S.measure :=
    hEval.comp_aestronglyMeasurable (hArec.prodMk (Lp.aestronglyMeasurable (x j)))
  apply hp.congr
  have hall : ∀ᵐ q ∂S.measure, ∀ i : Fin n,
      y i q = modelRows (sign q) (ξ i q) (x0 q) := ae_all_iff.2 hRows
  have hZero := same_actual_orbifold_core_slots_vanish_ae_where_the_zero_slot_vanishes
    S hGeom 1 k b
  filter_upwards [hall, hZero] with q hq hz
  by_cases hb : x0 q = 0
  · have hxj : x j q = 0 := hz hb j
    simp only [hxj, map_zero]
  · have hnorm : ‖x0 q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
    have heq : recovered q = fun i => WithLp.toLp 2 (ξ i q) := by
      funext i
      dsimp only [recovered]
      rw [hq i,
        the_same_native_cutoff_rows_recover_their_direction_without_orientation_measurability,
        smul_smul, inv_mul_cancel₀ hnorm, one_smul]
    rw [heq]

/-- The preceding conclusion in the literal physical weightedJet values of
the same core, including the original zero row in the cutoff equations. The
L2 representatives are used only through their fixed coeFn_toLp equalities. -/
theorem same_actual_core_cutoff_rows_supply_the_literal_physical_higher_products
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (k : ℕ)
      (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 k),
      let w := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val
      ∀ (n : ℕ) (sign : ASDGeometry.Complement S.completion → ℝ)
        (ξ : Fin n → ASDGeometry.Complement S.completion → Fin 4 → ℝ)
        (y : Fin n → ASDGeometry.Complement S.completion → NativeRows),
        (∀ i, AEStronglyMeasurable (y i) S.measure) →
        (∀ i, y i =ᵐ[S.measure] fun q => modelRows (sign q) (ξ i q) (w 0 q)) →
        ∀ (j : Fin (k + 1)) (Z : Type v) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
          (C : Type w) [TopologicalSpace C]
          (c : ASDGeometry.Complement S.completion → C),
          AEStronglyMeasurable c S.measure →
          ∀ (A : C × (Fin n → EuclideanSpace ℝ (Fin 4)) →
              CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j →L[ℝ] Z),
            Continuous A →
            AEStronglyMeasurable
              (fun q => A (c q, fun i => WithLp.toLp 2 (ξ i q)) (w j q)) S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro k b w n sign ξ y hy hRows j Z _ _ C _ c hc A hA
  let x := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 k b
  have hrep (l : Fin (k + 1)) : (fun q => x l q) =ᵐ[S.measure] w l :=
    (b.val.property.2 l).coeFn_toLp
  have hRowsX (i : Fin n) :
      y i =ᵐ[S.measure] fun q => modelRows (sign q) (ξ i q) (x 0 q) := by
    filter_upwards [hRows i, hrep 0] with q hq hx
    rw [hx]
    exact hq
  have h := same_actual_core_cutoff_rows_supply_continuous_coefficients_of_all_directions
    S hGeom k b n sign ξ y hy hRowsX j Z C c hc A hA
  apply h.congr
  filter_upwards [hrep j] with q hq
  rw [hq]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCoreProducts
