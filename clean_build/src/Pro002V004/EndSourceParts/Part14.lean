import Pro002V004.EndSourceParts.Part04
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenReferenceCoreCoverRows

section
noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationReferenceCore
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDMeasuredPRO002SameReferenceCoreValues
open Pro002V004.OriginalEndNativeCoreSupport
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private modelRows from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace Pro002V004.OriginalEndReferenceSupport
universe u v

/-- The given original reference output retains the very support of the
original core. All native derivatives use the original almost-everywhere
vanishing-jet theorem, and the supplied target frame is read literally. -/
theorem same_given_reference_core_output_keeps_its_actual_native_support
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let φ := S.weight;
    let μ := S.measure;
    let TY := ASDLinearization.TargetSpace μ 1;
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1;
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric μ
      S.reference.val.val S.nativeAdjoint 1 1;
    let d : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
      fun q => (φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q;
    let R := fun (y : TY) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q);
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e p, p ∈ endRegion e ↔
          ∃ (z : _root_.KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉
              Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (TY₁ : Submodule ℝ TY)
      (hTY₁ : (TY₁ : Set TY) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ ≃L[ℝ] TY₁)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ,
        R (IY f) =ᵐ[μ] fun q => targetFrame q (f q)) →
      ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace μ 1))
        (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
        (IX : X ≃L[ℝ] SX)
        (PRef : X →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ),
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1 φ 0 SX TY₁
          (IY.toContinuousLinearMap.comp (PRef.comp IX.symm.toContinuousLinearMap)) →
      ∀ (W : Set P) (b : Core) (x : X),
        (IX x : ASDLinearization.SourceSpace μ 1) = jet b →
        (∀ q : P, q ∉ W → b.val.val q = 0) →
        ∀ᵐ q ∂μ, q ∉ W → PRef x q = 0 := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro φ μ TY Core jet d R isR hRegular endRegion hOpen hRegion TY₁ hTY₁ IY targetFrame hRead
  intro SX X _ _ IX PRef hPRef W b x hX hZero
  have hRows := (same_given_reference_realizer_returns_each_original_core_with_the_same_two_jets
    S hGeom isR hRegular endRegion hOpen hRegion TY₁ hTY₁ IY targetFrame hRead
      SX X IX PRef hPRef b x hX).2
  have hSlots := same_actual_end_native_core_keeps_all_its_original_slot_supports
    S hGeom 1 SX hPRef.1 W b hZero
  filter_upwards [hRows,hRead (PRef x),hSlots (0 : Fin 2),hSlots (1 : Fin 2)]
    with q hr hf h0 h1
  intro hq
  have hz0 : jet b (0 : Fin 2) q = 0 := h0 hq
  have hz1 : jet b (1 : Fin 2) q = 0 := h1 hq
  apply (targetFrame q).injective
  have hrRead : R (IY (PRef x)) q =
      nativeFirstRows (preferredOrientationSign S.completion q) (jet b (1 : Fin 2) q) +
        modelRows (preferredOrientationSign S.completion q)
          (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i))
          (jet b (0 : Fin 2) q) := hr
  rw [←hf,hrRead,hz0,hz1]
  simp only [map_zero,add_zero]

end Pro002V004.OriginalEndReferenceSupport
end

end -- isolated original source unit
