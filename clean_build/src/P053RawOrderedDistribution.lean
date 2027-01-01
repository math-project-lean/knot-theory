import P053RawStageDistribution

/-! Degreewise native distributions on the original compact-test stages.
The seminorms are exactly the original compact coefficient jet seminorms,
now with every ordered degree-q slot. This includes all q=0,1,2,3,4 used
by the full de Rham root receiver. The form and physical normalization
are the existing raw global finite-jet form, with order zero in the action. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeCompactTestStages NativePhysicalWeakAction NativePositiveWeights NativeSobolevCompletion

namespace P053.RawOrderedDistribution
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {q : ℕ} (R : NativeOrderedTensorData A V B q)
local notation "Core" => NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R.toNativeLinearTransport
local instance coreAdd : AddCommGroup Core := inferInstance
local instance stageAdd (i : A.Chart) (K : Set A.Model) :
    AddCommGroup (nativeChartStage R.toNativeLinearTransport i K) := inferInstance

def jetSeminorm (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i)
    (N : ℕ) (slot : Fin q → Fin A.dimension) :
    Seminorm ℝ (nativeChartStage R.toNativeLinearTransport i K) :=
  (compactJetSeminorm (r := 3) hK N).comp
    (nativeCoefficientStageLinearMap R i (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (slot j))
      1 K hK hU)

def seminormFamily (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i) :
    SeminormFamily ℝ (nativeChartStage R.toNativeLinearTransport i K)
      (ℕ × (Fin q → Fin A.dimension)) :=
  fun p => jetSeminorm R i K hK hU p.1 p.2

def stageTopology (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i) :
    TopologicalSpace (nativeChartStage R.toNativeLinearTransport i K) :=
  (seminormFamily R i K hK hU).moduleFilterBasis.topology

theorem stage_withSeminorms (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i) :
    letI := stageTopology R i K hK hU
    WithSeminorms (seminormFamily R i K hK hU) := by
  letI := stageTopology R i K hK hU
  exact ⟨rfl⟩

theorem stageSize_probes (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i)
    (s : nativeChartStage R.toNativeLinearTransport i K) :
    stageSize R i K hK hU 1 s = ∑ a : Fin q → Fin A.dimension, seminormFamily R i K hK hU (0,a) s := rfl

def NativeDistributions := {T : Core →ₗ[ℝ] ℝ //
  ∀ i K (hK : IsCompact K) (hU : K ⊆ A.domain i),
    letI := stageTopology R i K hK hU
    Continuous (T.comp (nativeChartStage R.toNativeLinearTransport i K).subtype)}

theorem chartWeight_continuous (w : BaseWeight A) (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hU : K ⊆ A.domain i) :
    letI := stageTopology R i K hK hU
    Continuous (chartWeightMap R.toNativeLinearTransport w i K) := by
  letI := stageTopology R i K hK hU
  have ht := stage_withSeminorms R i K hK hU
  apply ht.continuous_of_isBounded ht
  intro p
  obtain ⟨D,hD,hb⟩ := coefficientWeight_bound R w i K hK hU p.1
  refine ⟨{p},⟨D,hD⟩,?_⟩
  simp only [Finset.sup_singleton]
  exact fun s => hb _ _ s

def weightAction (w : BaseWeight A) (T : NativeDistributions R) : NativeDistributions R := by
  refine ⟨T.val.comp (coreEquiv R.toNativeLinearTransport w).toLinearMap,?_⟩
  intro i K hK hU
  letI := stageTopology R i K hK hU
  exact (T.property i K hK hU).comp (chartWeight_continuous R w i K hK hU)

def weightEquiv (w : BaseWeight A) : NativeDistributions R ≃ NativeDistributions R where
  toFun := weightAction R w
  invFun := weightAction R (reciprocal w)
  left_inv T := by
    apply Subtype.ext; apply LinearMap.ext; intro s
    exact congrArg T.val ((coreEquiv R.toNativeLinearTransport w).apply_symm_apply s)
  right_inv T := by
    apply Subtype.ext; apply LinearMap.ext; intro s
    exact congrArg T.val ((coreEquiv R.toNativeLinearTransport w).symm_apply_apply s)

variable [MeasurableSpace M] [BorelSpace M]
  (L : RawAtlasScalarDescent.LiftComplete A)
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ] (r : ℝ≥0∞)
local notation "Form" => RawStageDistribution.orderedForm L C g hA hΓ hCov μ R r 0

theorem completed_continuous (u : completedCore Form)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i) :
    letI := stageTopology R i K hK hU
    Continuous ((weakCoreAction Form u).comp
      (nativeChartStage R.toNativeLinearTransport i K).subtype) := by
  letI := stageTopology R i K hK hU
  obtain ⟨D,hD,hb⟩ := RawStageDistribution.ordered_stage_norm_bound L C g hA hΓ hCov μ R r i K hK hU 1
  apply finiteProbe_continuous (seminormFamily R i K hK hU) (stage_withSeminorms R i K hK hU)
    ((weakCoreAction Form u).comp (nativeChartStage R.toNativeLinearTransport i K).subtype)
    (fun a : Fin q → Fin A.dimension => (0,a))
    (‖u‖ * D) (mul_nonneg (norm_nonneg u) hD)
  intro s
  have h := hb s
  rw [one_smul,stageSize_probes R i K hK hU s] at h
  exact (weakCoreAction_cauchySchwarz Form u s.val).trans
    ((mul_le_mul_of_nonneg_left h (norm_nonneg u)).trans_eq (mul_assoc _ _ _).symm)

def distribution : completedCore Form ↪ NativeDistributions R where
  toFun u := ⟨weakCoreAction Form u,completed_continuous R L C g hA hΓ hCov μ r u⟩
  inj' _ _ h := weakCoreAction_injective _ (congrArg Subtype.val h)

def weightedDistribution (w : BaseWeight A) (u : completedCore Form) : NativeDistributions R :=
  weightEquiv R w (distribution R L C g hA hΓ hCov μ r u)

theorem weighted_read (w : BaseWeight A) (u : completedCore Form) (t : Core) :
    (weightedDistribution R L C g hA hΓ hCov μ r w u).val t =
      inner ℝ u (coreInsertion Form (coreEquiv R.toNativeLinearTransport w t)) := rfl

#print axioms weightEquiv
#print axioms completed_continuous
#print axioms distribution
#print axioms weighted_read
end P053.RawOrderedDistribution
