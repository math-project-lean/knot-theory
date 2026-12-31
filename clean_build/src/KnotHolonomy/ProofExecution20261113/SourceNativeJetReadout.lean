import KnotHolonomy.ProofExecution20261113.NativeTensorComponents
import KnotHolonomy.ProofExecution20261113.SourceFirstJetReadout
import Mathlib.MeasureTheory.Function.LpSpace.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Bundle Manifold MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open SphereIntegration SingularAnalysis SingularAnalysis.FixedCone
open SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.SourceSmoothTensorAdmission
open KnotHolonomy.ProofExecution20261113.SourceTensorBorelReadout
open KnotHolonomy.ProofExecution20261113.SourceHigherJetReadout
open KnotHolonomy.ProofExecution20261113.NativeTensorComponents
open KnotHolonomy.ProofExecution20261113.TensorHSReadout
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
open KnotHolonomy.ProofExecution20261113.LiteralJetReadout
open scoped BigOperators Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise InnerProductSpace
run_cmd Lean.logInfo "SOURCE_NATIVE_READOUT:BEGIN_NOT_PASS"
namespace KnotHolonomy.ProofExecution20261113.SourceNativeJetReadout
local instance (K : Representative) : SecondCountableTopology (Complement K) := sourceSecondCountable K
private def oldFrame (K : Representative) (nu : ℝ) (hnu : nu ≠ 0) (q : Complement K)
    (i : Fin 3) : PhysicalTangent (BoundaryConeMetric.metric K nu hnu) q :=
  ⟨patchedConeFrame K nu 1 q i⟩
private theorem oldFrame_orthonormal (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (q : Complement K) : Orthonormal ℝ (oldFrame K nu hnu q) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  simpa only [oldFrame, PhysicalTangent.inner_eq_g, BoundaryConeMetric.metric_tensor_apply] using
    patchedConeFrame_inner K hnu 1 q i j
private theorem oldFrame_basis_exists (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (q : Complement K) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ (PhysicalTangent (BoundaryConeMetric.metric K nu hnu) q),
      ∀ i, b i = oldFrame K nu hnu q i := by
  have h := (oldFrame_orthonormal K nu hnu q).comp
    (fun i : (Set.univ : Set (Fin 3)) => i.val) Subtype.val_injective
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq
    (KnotHolonomy.ProofExecution20261113.PhysicalTensorReadout.physical_finrank (BoundaryConeMetric.metric K nu hnu) q)
  exact ⟨b, fun i => hb i (Set.mem_univ i)⟩
private def oldONB (K : Representative) (nu : ℝ) (hnu : nu ≠ 0) (q : Complement K) :
    OrthonormalBasis (Fin 3) ℝ (PhysicalTangent (BoundaryConeMetric.metric K nu hnu) q) :=
  Classical.choose (oldFrame_basis_exists K nu hnu q)
private theorem oldONB_value (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (q : Complement K) (i : Fin 3) : oldONB K nu hnu q i = oldFrame K nu hnu q i :=
  Classical.choose_spec (oldFrame_basis_exists K nu hnu q) i

def nativeReadout (K : Representative) (nu : ℝ) (hnu : nu ≠ 0) {p : ℕ} :
    Tensor (n := 3) (V := Bundle.Trivial (Complement K) HilbertSU2) p →ₗ[ℝ]
      (Complement K → EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) p)) where
  toFun T q := WithLp.toLp 2 (fun a =>
    ⟪T q (fun j => patchedConeFrame K nu 1 q (a.1 j)), coefficientONB a.2⟫_ℝ)
  map_add' T S := by
    funext q
    ext a
    simp [inner_add_left]
  map_smul' c T := by
    funext q
    ext a
    change ⟪c • T q (fun j => patchedConeFrame K nu 1 q (a.1 j)), coefficientONB a.2⟫_ℝ =
      c • ⟪T q (fun j => patchedConeFrame K nu 1 q (a.1 j)), coefficientONB a.2⟫_ℝ
    simp only [real_inner_smul_left, smul_eq_mul]

theorem nativeReadout_full_value (K : Representative) (nu : ℝ) (hnu : nu ≠ 0) (p : ℕ) :
    ⇑(nativeReadout K nu hnu (p := p)) = fun T q => WithLp.toLp 2
      (fun a => ⟪T q (fun j => patchedConeFrame K nu 1 q (a.1 j)), coefficientONB a.2⟫_ℝ) := rfl

theorem nativeReadout_contMDiff (K : Representative) (nu : ℝ) (hnu : nu ≠ 0) (p : ℕ)
    (T : Tensor (n := 3) (V := Bundle.Trivial (Complement K) HilbertSU2) p)
    (hT : SmoothTensor HilbertSU2 T) :
    ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) p)) ∞
      (nativeReadout K nu hnu T) := by
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, Index 3 (Module.finrank ℝ HilbertSU2) p → ℝ) ∞
      (fun q (a : Index 3 (Module.finrank ℝ HilbertSU2) p) => ⟪T q (fun j => patchedConeFrame K nu 1 q (a.1 j)), coefficientONB a.2⟫_ℝ) := by
    apply contMDiff_pi_space.mpr
    intro a
    exact (contDiff_inner (𝕜 := ℝ) (E := HilbertSU2)).comp_contMDiff
      (((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp
        (component K nu hnu T hT a.1).contMDiff).prodMk_space contMDiff_const)
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Index 3 (Module.finrank ℝ HilbertSU2) p => ℝ)).symm.toContinuousLinearMap).contMDiff.comp hc

theorem nativeReadout_point_norm (K : Representative) (nu : ℝ) (hnu : nu ≠ 0) (p : ℕ)
    (T : Tensor (n := 3) (V := Bundle.Trivial (Complement K) HilbertSU2) p) (q : Complement K) :
    ‖nativeReadout K nu hnu T q‖ = ‖originalTensorReadout HilbertSU2
      (BoundaryConeMetric.metric K nu hnu) q BoundaryOrbifoldSobolev.coefficientBasis (T q)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hn := coord_norm_sq (oldONB K nu hnu q) coefficientONB
    (physicalTensor (BoundaryConeMetric.metric K nu hnu) q (T q))
  have ho := originalTensorReadout_norm_sq HilbertSU2 (BoundaryConeMetric.metric K nu hnu) q
    BoundaryOrbifoldSobolev.coefficientBasis (oldONB K nu hnu q) (T q)
  have he : nativeReadout K nu hnu T q = coord (oldONB K nu hnu q) coefficientONB
      (physicalTensor (BoundaryConeMetric.metric K nu hnu) q (T q)) := by
    ext a
    change ⟪T q (fun j => patchedConeFrame K nu 1 q (a.1 j)), coefficientONB a.2⟫_ℝ = _
    simp only [coord_apply, physicalTensor_apply, oldONB_value, oldFrame]
  rw [he, hn, ho]

theorem nativeReadout_point_dist (K : Representative) (nu : ℝ) (hnu : nu ≠ 0) (p : ℕ)
    (T S : Tensor (n := 3) (V := Bundle.Trivial (Complement K) HilbertSU2) p) (q : Complement K) :
    ‖nativeReadout K nu hnu T q - nativeReadout K nu hnu S q‖ =
    ‖originalTensorReadout HilbertSU2 (BoundaryConeMetric.metric K nu hnu) q
      BoundaryOrbifoldSobolev.coefficientBasis (T q) - originalTensorReadout HilbertSU2
      (BoundaryConeMetric.metric K nu hnu) q BoundaryOrbifoldSobolev.coefficientBasis (S q)‖ := by
  simpa only [map_sub, Pi.sub_apply] using nativeReadout_point_norm K nu hnu p (T - S) q
run_cmd Lean.logInfo "SOURCE_NATIVE_READOUT:POINTWISE_NOT_PASS"

def scalarNativeJet (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) :
    Complement K → EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) (tensorRank 0 k)) :=
  nativeReadout K (n : ℝ) hn (scalarJetTensor K n hn A hA hreg u k)

private theorem scalar_old_eq (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) (q : Complement K) :
    BoundaryOrbifoldSobolev.scalarJet K n hn A hA u k q = originalTensorReadout HilbertSU2
      (BoundaryConeMetric.metric K (n : ℝ) hn) q BoundaryOrbifoldSobolev.coefficientBasis
      (scalarJetTensor K n hn A hA hreg u k q) := by
  have h := weightedJet_eq_smul_originalTensorReadout HilbertSU2
    (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA)
    BoundaryOrbifoldSobolev.coefficientBasis (fun _ => 1) (BoundaryOrbifoldSobolev.scalarTensor K u) k q
    (scalarJetTensor K n hn A hA hreg u k q) (scalarJetTensor_full_value K n hn A hA hreg u k q).symm
  simpa only [BoundaryOrbifoldSobolev.scalarJet, one_smul] using h

private theorem scalar_native_norm (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) (q : Complement K) :
    ‖scalarNativeJet K n hn A hA hreg u k q‖ = ‖BoundaryOrbifoldSobolev.scalarJet K n hn A hA u k q‖ := by
  rw [scalar_old_eq K n hn A hA hreg u k q]
  exact nativeReadout_point_norm K (n : ℝ) hn (tensorRank 0 k) (scalarJetTensor K n hn A hA hreg u k) q

theorem scalarJet_native_memLp (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) :
    MemLp (BoundaryOrbifoldSobolev.scalarJet K n hn A hA u k) 2 (patchedConeMeasure K (n : ℝ)) →
    MemLp (scalarNativeJet K n hn A hA hreg u k) 2 (patchedConeMeasure K (n : ℝ)) := by
  intro hold
  have hm : letI : MeasurableSpace (Complement K) := borel (Complement K); StronglyMeasurable (scalarNativeJet K n hn A hA hreg u k) := by
    letI : MeasurableSpace (Complement K) := borel (Complement K)
    letI : BorelSpace (Complement K) := ⟨rfl⟩
    exact (nativeReadout_contMDiff K (n : ℝ) hn (tensorRank 0 k)
      (scalarJetTensor K n hn A hA hreg u k) (scalarJetTensor_smooth K n hn A hA hreg u k)).continuous.stronglyMeasurable
  have heq : (inferInstance : MeasurableSpace (Complement K)) = borel (Complement K) := BorelSpace.measurable_eq
  rw [← heq] at hm
  exact hold.congr_norm hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun q => (scalar_native_norm K n hn A hA hreg u k q).symm))

def oneNativeJet (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) :
    Complement K → EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) (tensorRank 1 k)) :=
  nativeReadout K (n : ℝ) hn (oneJetTensor K n hn A hA hreg u k)

private theorem one_old_eq (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) (q : Complement K) :
    BoundaryOrbifoldSobolev.oneJet K n hn A hA u.2 k q = originalTensorReadout HilbertSU2
      (BoundaryConeMetric.metric K (n : ℝ) hn) q BoundaryOrbifoldSobolev.coefficientBasis
      (oneJetTensor K n hn A hA hreg u k q) := by
  have h := weightedJet_eq_smul_originalTensorReadout HilbertSU2
    (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA)
    BoundaryOrbifoldSobolev.coefficientBasis (fun _ => 1) (BoundaryOrbifoldSobolev.oneTensor K u.2) k q
    (oneJetTensor K n hn A hA hreg u k q) (oneJetTensor_full_value K n hn A hA hreg u k q).symm
  simpa only [BoundaryOrbifoldSobolev.oneJet, one_smul] using h

private theorem one_native_norm (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) (q : Complement K) :
    ‖oneNativeJet K n hn A hA hreg u k q‖ = ‖BoundaryOrbifoldSobolev.oneJet K n hn A hA u.2 k q‖ := by
  rw [one_old_eq K n hn A hA hreg u k q]
  exact nativeReadout_point_norm K (n : ℝ) hn (tensorRank 1 k) (oneJetTensor K n hn A hA hreg u k) q

theorem oneJet_native_memLp (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) :
    MemLp (BoundaryOrbifoldSobolev.oneJet K n hn A hA u.2 k) 2 (patchedConeMeasure K (n : ℝ)) →
    MemLp (oneNativeJet K n hn A hA hreg u k) 2 (patchedConeMeasure K (n : ℝ)) := by
  intro hold
  have hm : letI : MeasurableSpace (Complement K) := borel (Complement K); StronglyMeasurable (oneNativeJet K n hn A hA hreg u k) := by
    letI : MeasurableSpace (Complement K) := borel (Complement K)
    letI : BorelSpace (Complement K) := ⟨rfl⟩
    exact (nativeReadout_contMDiff K (n : ℝ) hn (tensorRank 1 k)
      (oneJetTensor K n hn A hA hreg u k) (oneJetTensor_smooth K n hn A hA hreg u k)).continuous.stronglyMeasurable
  have heq : (inferInstance : MeasurableSpace (Complement K)) = borel (Complement K) := BorelSpace.measurable_eq
  rw [← heq] at hm
  exact hold.congr_norm hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun q => (one_native_norm K n hn A hA hreg u k q).symm))

private theorem lp_distance_of_point_norm {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
    {f g F G : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (h : ∀ x, ‖f x - g x‖ = ‖F x - G x‖) :
    ‖hf.toLp f - hg.toLp g‖ = ‖hF.toLp F - hG.toLp G‖ := by
  rw [← MemLp.toLp_sub hf hg, ← MemLp.toLp_sub hF hG,
    MeasureTheory.Lp.norm_toLp, MeasureTheory.Lp.norm_toLp]
  congr 1
  exact eLpNorm_congr_norm_ae (hf.sub hg).aestronglyMeasurable
    (hF.sub hG).aestronglyMeasurable (Filter.Eventually.of_forall h)

theorem scalarJet_native_lp_distance (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u v : SmoothExtended K) (k : ℕ)
    (hu : MemLp (BoundaryOrbifoldSobolev.scalarJet K n hn A hA u k) 2 (patchedConeMeasure K (n : ℝ)))
    (hv : MemLp (BoundaryOrbifoldSobolev.scalarJet K n hn A hA v k) 2 (patchedConeMeasure K (n : ℝ))) :
    ‖hu.toLp (BoundaryOrbifoldSobolev.scalarJet K n hn A hA u k) - hv.toLp (BoundaryOrbifoldSobolev.scalarJet K n hn A hA v k)‖ =
    ‖(scalarJet_native_memLp K n hn A hA hreg u k hu).toLp (scalarNativeJet K n hn A hA hreg u k) -
      (scalarJet_native_memLp K n hn A hA hreg v k hv).toLp (scalarNativeJet K n hn A hA hreg v k)‖ := by
  apply lp_distance_of_point_norm hu hv (scalarJet_native_memLp K n hn A hA hreg u k hu)
    (scalarJet_native_memLp K n hn A hA hreg v k hv)
  intro q
  rw [scalar_old_eq K n hn A hA hreg u k q, scalar_old_eq K n hn A hA hreg v k q]
  exact (nativeReadout_point_dist K (n : ℝ) hn (tensorRank 0 k)
    (scalarJetTensor K n hn A hA hreg u k) (scalarJetTensor K n hn A hA hreg v k) q).symm

theorem oneJet_native_lp_distance (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u v : SmoothExtended K) (k : ℕ)
    (hu : MemLp (BoundaryOrbifoldSobolev.oneJet K n hn A hA u.2 k) 2 (patchedConeMeasure K (n : ℝ)))
    (hv : MemLp (BoundaryOrbifoldSobolev.oneJet K n hn A hA v.2 k) 2 (patchedConeMeasure K (n : ℝ))) :
    ‖hu.toLp (BoundaryOrbifoldSobolev.oneJet K n hn A hA u.2 k) - hv.toLp (BoundaryOrbifoldSobolev.oneJet K n hn A hA v.2 k)‖ =
    ‖(oneJet_native_memLp K n hn A hA hreg u k hu).toLp (oneNativeJet K n hn A hA hreg u k) -
      (oneJet_native_memLp K n hn A hA hreg v k hv).toLp (oneNativeJet K n hn A hA hreg v k)‖ := by
  apply lp_distance_of_point_norm hu hv (oneJet_native_memLp K n hn A hA hreg u k hu)
    (oneJet_native_memLp K n hn A hA hreg v k hv)
  intro q
  rw [one_old_eq K n hn A hA hreg u k q, one_old_eq K n hn A hA hreg v k q]
  exact (nativeReadout_point_dist K (n : ℝ) hn (tensorRank 1 k)
    (oneJetTensor K n hn A hA hreg u k) (oneJetTensor K n hn A hA hreg v k) q).symm

run_cmd Lean.logInfo "SOURCE_NATIVE_READOUT:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.SourceNativeJetReadout
