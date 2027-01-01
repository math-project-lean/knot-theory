import KnotHolonomy.ContractRevision20261020.NativeNormalCoverPhysicalSobolev
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverPatchCutoff
import KnotHolonomy.ContractRevision20261020.NativeLocalSobolevEnergy

/-! A genuine ambient normal neighborhood has a uniform fourth-power
estimate, with all energy inside any prescribed ambient open outer
neighborhood. The tensor and its first derivative are the same original
geometric objects throughout. All coefficient-selector measurability
is avoided by the verified scalar intrinsic norm continuity. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverAmbientSobolev
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open NativeCovariantCalculus NativeRegularizedNormLimit NativeLocalSobolevEnergy
open NativeNormalComplementChart NativeNormalCoverCompactLp
open NativeNormalCoverPhysicalSobolev NativeNormalCoverPatchCutoff

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
theorem actualOrbifoldTensor_ambient_normal_energy
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (p : Completion.Ambient d) (hp : p ∈ (S.atlas.charts s).chart.chart.target)
    (A : Set (Completion.Ambient d)) (hA : IsOpen A) (hpA : p ∈ A) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ V : Set (Completion.Ambient d), IsOpen V ∧ p ∈ V ∧
      ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ (r : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle r)
        (hT : SmoothTensor ASDAdjoint.AdjointModel T),
        ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) r T →
        (∫⁻ q in (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' V,
          ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
            (fun _ => 1) T q‖ₑ^4 ∂S.measure) ≤ L *
        (∫⁻ q in (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' A,
          ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
            (fun _ => 1) T q‖ₑ^2 +
          ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
            (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val T hT) q‖ₑ^2 ∂S.measure)^2 := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨Q,hQ,hQsource,psi,hpsi,hcompact,hsub,houter,V,hV,hpV,hVeq,hone⟩ :=
    actualNormalCover_ambient_patch_cutoff S.completion nu (S.atlas.charts s).chart q₀ p hp A hA hpA
  let W := interior Q ∩ (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀).source
  have hW : MeasurableSet W := (isOpen_interior.inter
    (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀).open_source).measurableSet
  obtain ⟨C,hC,hphysical⟩ := actualOrbifoldTensor_physical_patch_L4 S hS q₀ s psi hpsi hcompact hsub
    Q hQ W hW (inter_subset_left.trans interior_subset) inter_subset_right hone
  refine ⟨V,hV,hpV,16 * C ^ 4,nativeLocalEnergyConstant_lt_top C hC,?_⟩
  intro r T hT hOrb
  let N0 := fun q => ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis (fun _ => 1) T q‖
  let N1 := fun q => ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis (fun _ => 1)
      (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T hT) q‖
  have hN0 : Continuous N0 := actualAdjointTensorNorm_continuous S.bundle S.adjoint
    S.metricData.metric ASDDomains.coefficientBasis T hT
  have hDT := nativeCovariantTensor_smooth ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
    S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT
  have hN1 : Continuous N1 := actualAdjointTensorNorm_continuous S.bundle S.adjoint
    S.metricData.metric ASDDomains.coefficientBasis _ hDT
  have hL4 : eLpNorm N0 4 (S.measure.restrict (Subtype.val ⁻¹' V)) ≤
      C * (eLpNorm N0 2 (S.measure.restrict (Subtype.val ⁻¹' A)) +
        eLpNorm N1 2 (S.measure.restrict (Subtype.val ⁻¹' A))) := by
    rw [hVeq]
    apply (hphysical r T hT hOrb).trans
    exact _root_.mul_le_mul_right (add_le_add
      (eLpNorm_mono_measure N0 (Measure.restrict_mono houter le_rfl))
      (eLpNorm_mono_measure N1 (Measure.restrict_mono houter le_rfl))) C
  have h := nativeLocalEnergy_bound_of_L4_norm_bound S.measure N0 N1
    hN0.aestronglyMeasurable hN1.aestronglyMeasurable (Subtype.val ⁻¹' V) (Subtype.val ⁻¹' A) C hL4
  simpa only [N0,N1,enorm_norm] using h

#print axioms actualOrbifoldTensor_ambient_normal_energy

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverAmbientSobolev
