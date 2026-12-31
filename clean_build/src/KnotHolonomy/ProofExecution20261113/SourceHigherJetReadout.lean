import KnotHolonomy.ProofExecution20261113.HigherCovariantJets
import KnotHolonomy.ProofExecution20261113.LocalNativeConnectionRegularity
import KnotHolonomy.ProofExecution20261113.SourceTensorBorelReadout
import KnotHolonomy.ProofExecution20261113.LiteralJetReadout

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open Function
open Bundle
open Manifold
open MeasureTheory
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ManifoldConnections
open SphereIntegration
open SingularAnalysis.FixedCone
open SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.HigherCovariantJets
open KnotHolonomy.ProofExecution20261113.LocalNativeConnectionRegularity
open KnotHolonomy.ProofExecution20261113.SourceSmoothTensorAdmission
open KnotHolonomy.ProofExecution20261113.SourceTensorBorelReadout
open KnotHolonomy.ProofExecution20261113.GlobalTrivialTensorReadout
open KnotHolonomy.ProofExecution20261113.TensorHSReadout
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open KnotHolonomy.ProofExecution20261113.ChartSmoothMetricFrame
open KnotHolonomy.ProofExecution20261113.LiteralJetReadout
open scoped BigOperators Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise InnerProductSpace
run_cmd Lean.logInfo "SOURCE_HIGHER:BEGIN_NOT_PASS"
namespace KnotHolonomy.ProofExecution20261113.SourceHigherJetReadout

local instance (K : Representative) : SecondCountableTopology (Complement K) := sourceSecondCountable K

def scalarJetTensor (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) : Tensor (n := 3) (V := Bundle.Trivial (Complement K) HilbertSU2) (tensorRank 0 k) :=
  smoothJetTensor HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA) (BoundaryOrbifoldSobolev.scalarTensor K u) (scalarTensor_smooth K u)
    (normConnection_contMDiffOn K A hA hreg) k

def scalarJetReadout (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) : Complement K → EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) (tensorRank 0 k)) :=
  globalReadout (BoundaryConeMetric.metric K (n : ℝ) hn) coefficientONB (scalarJetTensor K n hn A hA hreg u k)

theorem scalarJetTensor_smooth (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) :
    SmoothTensor HilbertSU2 (scalarJetTensor K n hn A hA hreg u k) := by
  exact smoothJetTensor_smooth HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA) (BoundaryOrbifoldSobolev.scalarTensor K u) (scalarTensor_smooth K u) (normConnection_contMDiffOn K A hA hreg) k

theorem scalarJetTensor_full_value (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) :
    ∀ q : Complement K, ⇑((scalarJetTensor K n hn A hA hreg u k) q) = fun v => jetAt HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA) (BoundaryOrbifoldSobolev.scalarTensor K u) k q v := by
  intro q
  exact smoothJetTensor_full_value HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA) (BoundaryOrbifoldSobolev.scalarTensor K u) (scalarTensor_smooth K u) (normConnection_contMDiffOn K A hA hreg) k q

theorem scalarJetReadout_stronglyMeasurable (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) :
    letI : MeasurableSpace (Complement K) := borel (Complement K); StronglyMeasurable (scalarJetReadout K n hn A hA hreg u k) := by
  letI : MeasurableSpace (Complement K) := borel (Complement K)
  letI : BorelSpace (Complement K) := ⟨rfl⟩
  exact globalReadout_stronglyMeasurable _ _ _ (scalarJetTensor_smooth K n hn A hA hreg u k)

theorem scalarJetReadout_norm (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) :
    ∀ q : Complement K, ‖(scalarJetReadout K n hn A hA hreg u k) q‖ = ‖(BoundaryOrbifoldSobolev.scalarJet K n hn A hA u k) q‖ := by
  intro q
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  obtain ⟨a, hs, hnew⟩ := globalReadout_selected_norm_sq (BoundaryConeMetric.metric K (n : ℝ) hn) coefficientONB (scalarJetTensor K n hn A hA hreg u k) q
  let bE := (((extChartAt (𝓡 3) a).left_inv hs ▸
    physicalONB (BoundaryConeMetric.metric K (n : ℝ) hn) a (extChartAt (𝓡 3) a q)
      ((extChartAt (𝓡 3) a).map_source hs)) :
        OrthonormalBasis (Fin 3) ℝ (PhysicalTangent (BoundaryConeMetric.metric K (n : ℝ) hn) q))
  have hold := weightedJet_norm_sq_of_jetAt HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA)
    BoundaryOrbifoldSobolev.coefficientBasis (fun _ => 1) (BoundaryOrbifoldSobolev.scalarTensor K u) k q ((scalarJetTensor K n hn A hA hreg u k) q)
    (scalarJetTensor_full_value K n hn A hA hreg u k q).symm bE
  change ‖(scalarJetReadout K n hn A hA hreg u k) q‖ ^ 2 = ‖(BoundaryOrbifoldSobolev.scalarJet K n hn A hA u k) q‖ ^ 2
  change ‖(scalarJetReadout K n hn A hA hreg u k) q‖ ^ 2 = _ at hnew
  change ‖(BoundaryOrbifoldSobolev.scalarJet K n hn A hA u k) q‖ ^ 2 = _ at hold
  simp only [one_pow, one_mul] at hold
  exact hnew.trans hold.symm

theorem scalarJetReadout_memLp (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) :
    MemLp (BoundaryOrbifoldSobolev.scalarJet K n hn A hA u k) 2 (patchedConeMeasure K (n : ℝ)) → MemLp (scalarJetReadout K n hn A hA hreg u k) 2 (patchedConeMeasure K (n : ℝ)) := by
  intro hold
  have hm := scalarJetReadout_stronglyMeasurable K n hn A hA hreg u k
  have heq : (inferInstance : MeasurableSpace (Complement K)) = borel (Complement K) := BorelSpace.measurable_eq
  rw [← heq] at hm
  exact hold.congr_norm hm.aestronglyMeasurable (Filter.Eventually.of_forall (fun q => (scalarJetReadout_norm K n hn A hA hreg u k q).symm))

run_cmd Lean.logInfo "SOURCE_HIGHER:SCALAR_NOT_PASS"

def oneJetTensor (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) : Tensor (n := 3) (V := Bundle.Trivial (Complement K) HilbertSU2) (tensorRank 1 k) :=
  smoothJetTensor HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA) (BoundaryOrbifoldSobolev.oneTensor K u.2) (oneTensor_smooth K u)
    (normConnection_contMDiffOn K A hA hreg) k

def oneJetReadout (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) : Complement K → EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) (tensorRank 1 k)) :=
  globalReadout (BoundaryConeMetric.metric K (n : ℝ) hn) coefficientONB (oneJetTensor K n hn A hA hreg u k)

theorem oneJetTensor_smooth (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) :
    SmoothTensor HilbertSU2 (oneJetTensor K n hn A hA hreg u k) := by
  exact smoothJetTensor_smooth HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA) (BoundaryOrbifoldSobolev.oneTensor K u.2) (oneTensor_smooth K u) (normConnection_contMDiffOn K A hA hreg) k

theorem oneJetTensor_full_value (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) :
    ∀ q : Complement K, ⇑((oneJetTensor K n hn A hA hreg u k) q) = fun v => jetAt HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA) (BoundaryOrbifoldSobolev.oneTensor K u.2) k q v := by
  intro q
  exact smoothJetTensor_full_value HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA) (BoundaryOrbifoldSobolev.oneTensor K u.2) (oneTensor_smooth K u) (normConnection_contMDiffOn K A hA hreg) k q

theorem oneJetReadout_stronglyMeasurable (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) :
    letI : MeasurableSpace (Complement K) := borel (Complement K); StronglyMeasurable (oneJetReadout K n hn A hA hreg u k) := by
  letI : MeasurableSpace (Complement K) := borel (Complement K)
  letI : BorelSpace (Complement K) := ⟨rfl⟩
  exact globalReadout_stronglyMeasurable _ _ _ (oneJetTensor_smooth K n hn A hA hreg u k)

theorem oneJetReadout_norm (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) :
    ∀ q : Complement K, ‖(oneJetReadout K n hn A hA hreg u k) q‖ = ‖(BoundaryOrbifoldSobolev.oneJet K n hn A hA u.2 k) q‖ := by
  intro q
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  obtain ⟨a, hs, hnew⟩ := globalReadout_selected_norm_sq (BoundaryConeMetric.metric K (n : ℝ) hn) coefficientONB (oneJetTensor K n hn A hA hreg u k) q
  let bE := (((extChartAt (𝓡 3) a).left_inv hs ▸
    physicalONB (BoundaryConeMetric.metric K (n : ℝ) hn) a (extChartAt (𝓡 3) a q)
      ((extChartAt (𝓡 3) a).map_source hs)) :
        OrthonormalBasis (Fin 3) ℝ (PhysicalTangent (BoundaryConeMetric.metric K (n : ℝ) hn) q))
  have hold := weightedJet_norm_sq_of_jetAt HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA)
    BoundaryOrbifoldSobolev.coefficientBasis (fun _ => 1) (BoundaryOrbifoldSobolev.oneTensor K u.2) k q ((oneJetTensor K n hn A hA hreg u k) q)
    (oneJetTensor_full_value K n hn A hA hreg u k q).symm bE
  change ‖(oneJetReadout K n hn A hA hreg u k) q‖ ^ 2 = ‖(BoundaryOrbifoldSobolev.oneJet K n hn A hA u.2 k) q‖ ^ 2
  change ‖(oneJetReadout K n hn A hA hreg u k) q‖ ^ 2 = _ at hnew
  change ‖(BoundaryOrbifoldSobolev.oneJet K n hn A hA u.2 k) q‖ ^ 2 = _ at hold
  simp only [one_pow, one_mul] at hold
  exact hnew.trans hold.symm

theorem oneJetReadout_memLp (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (u : SmoothExtended K) (k : ℕ) :
    MemLp (BoundaryOrbifoldSobolev.oneJet K n hn A hA u.2 k) 2 (patchedConeMeasure K (n : ℝ)) → MemLp (oneJetReadout K n hn A hA hreg u k) 2 (patchedConeMeasure K (n : ℝ)) := by
  intro hold
  have hm := oneJetReadout_stronglyMeasurable K n hn A hA hreg u k
  have heq : (inferInstance : MeasurableSpace (Complement K)) = borel (Complement K) := BorelSpace.measurable_eq
  rw [← heq] at hm
  exact hold.congr_norm hm.aestronglyMeasurable (Filter.Eventually.of_forall (fun q => (oneJetReadout_norm K n hn A hA hreg u k q).symm))

run_cmd Lean.logInfo "SOURCE_HIGHER:ONE_NOT_PASS"

run_cmd Lean.logInfo "SOURCE_HIGHER:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.SourceHigherJetReadout
