import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E01
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02Target

/-! Same fixed E01. Actual native finite real coefficient test stages, not an
assumed smooth distribution embedding or elliptic estimate. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeCompactTestStages
open NativeFiniteJets NativeTargetJets
universe u v

variable {d r : ℕ} {K : Set (NativeE d)}

theorem continuous_stageFiniteOrder (hK : IsCompact K)
    (T : testStage d r K →ₗ[ℝ] ℝ)
    (hT : letI := compactStageTopology (r := r) hK; Continuous T) :
    StageFiniteOrder T := by
  letI : TopologicalSpace (testStage d r K) := compactStageTopology (r := r) hK
  let p : SeminormFamily ℝ (testStage d r K) ℕ := fun N => compactJetSeminorm hK N
  let q : Seminorm ℝ (testStage d r K) := (normSeminorm ℝ ℝ).comp T
  have hq : Continuous (fun f => q f) := hT.norm
  obtain ⟨S,C,hC,hbound⟩ := Seminorm.bound_of_continuous
    (compactStage_withSeminorms (r := r) hK) q hq
  let N : ℕ := S.sup id
  have hs : S.sup p ≤ p N := by
    apply Finset.sup_le
    intro n hn f
    exact jetMax_mono hK (Finset.le_sup (f := id) hn) f
  refine ⟨N,(C : ℝ),C.property,?_⟩
  intro f
  calc
    ‖T f‖ = q f := rfl
    _ ≤ (C • S.sup p) f := hbound f
    _ ≤ (C • p N) f := by
      change (C : ℝ) * (S.sup p) f ≤ (C : ℝ) * (p N) f
      exact mul_le_mul_of_nonneg_left (hs f) C.property
    _ = (C : ℝ) * jetMax N f := rfl

theorem stage_continuous_iff_finiteOrder (hK : IsCompact K)
    (T : testStage d r K →ₗ[ℝ] ℝ) :
    (letI := compactStageTopology (r := r) hK; Continuous T) ↔ StageFiniteOrder T :=
  ⟨continuous_stageFiniteOrder hK T, stageFiniteOrder_continuous hK T⟩

/-- Compact support strictly inside an open chart makes zero extension smooth.
This is proved from local smoothness, never supplied as a desired test property. -/
theorem contDiff_of_compact_inside {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (NativeE d)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (f : NativeE d → F) (hf : ContDiffOn ℝ ∞ f U)
    (hsupp : ∀ x ∉ K, f x = 0) : ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hf.contDiffAt (hU.mem_nhds hx)
  · have hxK : x ∉ K := fun h => hx (hKU h)
    have heq : f =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact hsupp y hy
    exact contDiffAt_const.congr_of_eventuallyEq heq

variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}

/-- Literal fixed native tensor-slot readout in the actual rank-three real colour
frame. The finite slot family supplies scalar/source/SD coefficient data. -/
def nativeColourReadout {q : ℕ} (B : NativeAdjointData A V)
    (i : A.Chart) (w : Fin q → A.Model) : NativeOrdered A.dimension q (V i) →L[ℝ] NativeE 3 :=
  (Geometry.GG37.nativeColour A V B i).toContinuousLinearEquiv.toContinuousLinearMap.comp (orderedEvaluation w)

def nativeCoefficientTest {q : ℕ} (R : NativeOrderedTensorData A V B q)
    (i : A.Chart) (w : Fin q → A.Model) (c : ℝ)
    (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R.toNativeLinearTransport)
    (hsupp : ∀ x ∉ K, s.val i x = 0) : testStage A.dimension 3 K := by
  let L := nativeColourReadout B i w
  refine ⟨fun x => c • L (s.val i x), ?_, ?_⟩
  · apply contDiff_of_compact_inside (A.domain_open i) hK hKU
    · exact (show ContDiffOn ℝ ∞ (fun _ : A.Model => c) (A.domain i) from contDiffOn_const).smul
        (L.contDiff.comp_contDiffOn (s.property.1 i))
    · intro x hx
      change c • L (s.val i x) = 0
      rw [hsupp x hx, map_zero, smul_zero]
  · intro x hx
    change c • L (s.val i x) = 0
    rw [hsupp x hx, map_zero, smul_zero]

/-- Actual scalar coefficient stage (unique zero-slot tuple). -/
def scalarCoefficientTest (R0 : NativeOrderedTensorData A V B 0)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (s : ActualNativeCores.Scalar A V B R0) (hsupp : ∀ x ∉ K, s.val i x = 0) :
    testStage A.dimension 3 K :=
  nativeCoefficientTest R0 i Fin.elim0 1 K hK hKU s hsupp

/-- Actual degree-one source coefficient, for each of the finitely many slots. -/
def sourceCoefficientTest (R1 : NativeOrderedTensorData A V B 1)
    (i : A.Chart) (a : Fin A.dimension) (K : Set A.Model)
    (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (s : ActualNativeCores.Source A V B R1) (hsupp : ∀ x ∉ K, s.val i x = 0) :
    testStage A.dimension 3 K :=
  nativeCoefficientTest R1 i (fun _ => EuclideanSpace.basisFun (Fin A.dimension) ℝ a)
    1 K hK hKU s hsupp

/-- Genuine SD coefficient normalization: one over sqrt(2), not the ordered
coefficient-one metric. Alternation and self-duality remain original core data. -/
def selfDualCoefficientTest (Ra : NativeAlternatingTensorData A V B 2)
    (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (i : A.Chart) (a : Fin 2 → Fin A.dimension) (K : Set A.Model)
    (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (s : ActualNativeCores.SelfDual A V B Ra H)
    (hsupp : ∀ x ∉ K, s.val.val i x = 0) : testStage A.dimension 3 K := by
  let t := alternatingCoreToOrdered Ra R2 s.val
  apply nativeCoefficientTest R2 i
    (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j))
    (Real.sqrt 2)⁻¹ K hK hKU t
  intro x hx
  change (s.val.val i x).toContinuousMultilinearMap = 0
  rw [hsupp x hx]
  rfl

/-- Fixed full-chart compact support is a test-stage membership condition,
not an additional hypothesis on the original operator or geometry. -/
def nativeChartStage {F : A.Chart → Type v}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (R : NativeLinearTransport A F) (i : A.Chart) (K : Set A.Model) :
    Submodule ℝ (NativeCompactCore.Core A F R) where
  carrier := {s | (∀ x ∉ K, s.val i x = 0) ∧
    ∀ j y, y ∈ A.domain j → A.projection j y ∉ A.projection i '' K → s.val j y = 0}
  zero_mem' := by
    constructor <;> intros <;> rfl
  add_mem' := by
    intro s t hs ht
    constructor
    · intro x hx
      change s.val i x + t.val i x = 0
      rw [hs.1 x hx,ht.1 x hx,add_zero]
    · intro j y hy hout
      change s.val j y + t.val j y = 0
      rw [hs.2 j y hy hout,ht.2 j y hy hout,add_zero]
  smul_mem' := by
    intro c s hs
    constructor
    · intro x hx
      change c • s.val i x = 0
      rw [hs.1 x hx,smul_zero]
    · intro j y hy hout
      change c • s.val j y = 0
      rw [hs.2 j y hy hout,smul_zero]

def nativeCoefficientStageLinearMap {q : ℕ} (R : NativeOrderedTensorData A V B q)
    (i : A.Chart) (w : Fin q → A.Model) (c : ℝ)
    (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i) :
    nativeChartStage R.toNativeLinearTransport i K →ₗ[ℝ] testStage A.dimension 3 K where
  toFun s := nativeCoefficientTest R i w c K hK hKU s.val s.property.1
  map_add' := by
    intro s t
    apply Subtype.ext
    funext x
    change c • nativeColourReadout B i w (s.val.val i x + t.val.val i x) =
      c • nativeColourReadout B i w (s.val.val i x) + c • nativeColourReadout B i w (t.val.val i x)
    rw [map_add,smul_add]
  map_smul' := by
    intro a s
    apply Subtype.ext
    funext x
    change c • nativeColourReadout B i w (a • s.val.val i x) =
      a • (c • nativeColourReadout B i w (s.val.val i x))
    rw [map_smul]
    exact smul_comm _ _ _

def selfDualChartStage (Ra : NativeAlternatingTensorData A V B 2)
    (H : NativeHodgeTwoData A V) (i : A.Chart) (K : Set A.Model) :
    Submodule ℝ (ActualNativeCores.SelfDual A V B Ra H) where
  carrier := {s | (∀ x ∉ K, s.val.val i x = 0) ∧
    ∀ j y, y ∈ A.domain j → A.projection j y ∉ A.projection i '' K → s.val.val j y = 0}
  zero_mem' := by
    constructor <;> intros <;> rfl
  add_mem' := by
    intro s t hs ht
    constructor
    · intro x hx
      change s.val.val i x + t.val.val i x = 0
      rw [hs.1 x hx,ht.1 x hx,add_zero]
    · intro j y hy hout
      change s.val.val j y + t.val.val j y = 0
      rw [hs.2 j y hy hout,ht.2 j y hy hout,add_zero]
  smul_mem' := by
    intro c s hs
    constructor
    · intro x hx
      change c • s.val.val i x = 0
      rw [hs.1 x hx,smul_zero]
    · intro j y hy hout
      change c • s.val.val j y = 0
      rw [hs.2 j y hy hout,smul_zero]

def selfDualStageToOrdered (Ra : NativeAlternatingTensorData A V B 2)
    (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (i : A.Chart) (K : Set A.Model) :
    selfDualChartStage Ra H i K →ₗ[ℝ] nativeChartStage R2.toNativeLinearTransport i K where
  toFun s := ⟨alternatingCoreToOrdered Ra R2 s.val.val, by
    constructor
    · intro x hx
      change (s.val.val.val i x).toContinuousMultilinearMap = 0
      rw [s.property.1 x hx]
      rfl
    · intro j y hy hout
      change (s.val.val.val j y).toContinuousMultilinearMap = 0
      rw [s.property.2 j y hy hout]
      rfl⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- Literal scalar and genuine SD compact test factors, retaining I01 overlap laws. -/
abbrev actualTargetTestStage (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (i : A.Chart) (K : Set A.Model) :=
  nativeChartStage R0.toNativeLinearTransport i K × selfDualChartStage Ra H i K

def targetStageInsertion (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (i : A.Chart) (K : Set A.Model) :
    actualTargetTestStage R0 Ra H i K →ₗ[ℝ] ActualNativeCores.Target A V B Ra H R0 where
  toFun s := (s.1.val,s.2.val)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- All actual target coefficient slots. This is a redundant finite coordinate
family constrained by the original SD carrier, never a free ordered target. -/
def targetStageCoefficientMap (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
    (H : NativeHodgeTwoData A V) (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (slot : Unit ⊕ (Fin 2 → Fin A.dimension)) :
    actualTargetTestStage R0 Ra H i K →ₗ[ℝ] testStage A.dimension 3 K :=
  match slot with
  | Sum.inl _ => (nativeCoefficientStageLinearMap R0 i Fin.elim0 1 K hK hKU).comp
      (LinearMap.fst ℝ _ _)
  | Sum.inr a => (nativeCoefficientStageLinearMap R2 i
      (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j))
      (Real.sqrt 2)⁻¹ K hK hKU).comp
      ((selfDualStageToOrdered Ra R2 H i K).comp (LinearMap.snd ℝ _ _))

-- Cache the existing inherited algebra instances; no new algebraic hypothesis.
local instance selfDualStageBaseAddComm (Ra : NativeAlternatingTensorData A V B 2)
    (H : NativeHodgeTwoData A V) : AddCommGroup (ActualNativeCores.SelfDual A V B Ra H) :=
  inferInstance

local instance targetTestStageAddComm (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (i : A.Chart) (K : Set A.Model) : AddCommGroup (actualTargetTestStage R0 Ra H i K) :=
  inferInstance

def actualTargetJetSeminorm (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
    (H : NativeHodgeTwoData A V) (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hKU : K ⊆ A.domain i) (N : ℕ)
    (slot : Unit ⊕ (Fin 2 → Fin A.dimension)) :
    Seminorm ℝ (actualTargetTestStage R0 Ra H i K) := by
  letI : AddCommGroup (ActualNativeCores.SelfDual A V B Ra H) := inferInstance
  letI : AddCommGroup (actualTargetTestStage R0 Ra H i K) := inferInstance
  exact (compactJetSeminorm (r := 3) hK N).comp (targetStageCoefficientMap R0 Ra R2 H i K hK hKU slot)

def actualSourceJetSeminorm (R1 : NativeOrderedTensorData A V B 1)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (N : ℕ) (a : Fin A.dimension) :
    Seminorm ℝ (nativeChartStage R1.toNativeLinearTransport i K) := by
  letI : AddCommGroup (nativeChartStage R1.toNativeLinearTransport i K) := inferInstance
  exact (compactJetSeminorm (r := 3) hK N).comp (nativeCoefficientStageLinearMap R1 i
    (fun _ => EuclideanSpace.basisFun (Fin A.dimension) ℝ a) 1 K hK hKU)

theorem nativeChartStage_fixed_support {F : A.Chart → Type v}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (R : NativeLinearTransport A F) (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hKU : K ⊆ A.domain i) (s : nativeChartStage R i K) :
    IsCompact (A.projection i '' K) ∧
      ∀ j y, y ∈ A.domain j → A.projection j y ∉ A.projection i '' K → s.val.val j y = 0 :=
  ⟨hK.image_of_continuousOn ((A.projection_continuous i).mono hKU), s.property.2⟩

def actualTargetSeminormFamily (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
    (H : NativeHodgeTwoData A V) (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hKU : K ⊆ A.domain i) :
    SeminormFamily ℝ (actualTargetTestStage R0 Ra H i K)
      (ℕ × (Unit ⊕ (Fin 2 → Fin A.dimension))) :=
  fun p => actualTargetJetSeminorm R0 Ra R2 H i K hK hKU p.1 p.2

def actualTargetStageTopology (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
    (H : NativeHodgeTwoData A V) (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hKU : K ⊆ A.domain i) :
    TopologicalSpace (actualTargetTestStage R0 Ra H i K) :=
  (actualTargetSeminormFamily R0 Ra R2 H i K hK hKU).moduleFilterBasis.topology

theorem actualTargetStage_withSeminorms (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
    (H : NativeHodgeTwoData A V) (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hKU : K ⊆ A.domain i) :
    letI := actualTargetStageTopology R0 Ra R2 H i K hK hKU
    WithSeminorms (actualTargetSeminormFamily R0 Ra R2 H i K hK hKU) := by
  letI := actualTargetStageTopology R0 Ra R2 H i K hK hKU
  exact ⟨rfl⟩

theorem actualTargetCoefficient_continuous (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
    (H : NativeHodgeTwoData A V) (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (slot : Unit ⊕ (Fin 2 → Fin A.dimension)) :
    letI := actualTargetStageTopology R0 Ra R2 H i K hK hKU
    letI := compactStageTopology (r := 3) hK
    Continuous (targetStageCoefficientMap R0 Ra R2 H i K hK hKU slot) := by
  letI := actualTargetStageTopology R0 Ra R2 H i K hK hKU
  letI := compactStageTopology (r := 3) hK
  apply (actualTargetStage_withSeminorms R0 Ra R2 H i K hK hKU).continuous_of_isBounded
    (compactStage_withSeminorms (r := 3) hK)
  intro N
  refine ⟨{(N,slot)},1,?_⟩
  simp only [Finset.sup_singleton,one_smul]
  exact le_refl _

def actualSourceSeminormFamily (R1 : NativeOrderedTensorData A V B 1)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i) :
    SeminormFamily ℝ (nativeChartStage R1.toNativeLinearTransport i K) (ℕ × Fin A.dimension) :=
  fun p => actualSourceJetSeminorm R1 i K hK hKU p.1 p.2

def actualSourceStageTopology (R1 : NativeOrderedTensorData A V B 1)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i) :
    TopologicalSpace (nativeChartStage R1.toNativeLinearTransport i K) :=
  (actualSourceSeminormFamily R1 i K hK hKU).moduleFilterBasis.topology

theorem actualSourceStage_withSeminorms (R1 : NativeOrderedTensorData A V B 1)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i) :
    letI := actualSourceStageTopology R1 i K hK hKU
    WithSeminorms (actualSourceSeminormFamily R1 i K hK hKU) := by
  letI := actualSourceStageTopology R1 i K hK hKU
  exact ⟨rfl⟩

theorem actualSourceCoefficient_continuous (R1 : NativeOrderedTensorData A V B 1)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (a : Fin A.dimension) :
    letI := actualSourceStageTopology R1 i K hK hKU
    letI := compactStageTopology (r := 3) hK
    Continuous (nativeCoefficientStageLinearMap R1 i
      (fun _ => EuclideanSpace.basisFun (Fin A.dimension) ℝ a) 1 K hK hKU) := by
  letI := actualSourceStageTopology R1 i K hK hKU
  letI := compactStageTopology (r := 3) hK
  apply (actualSourceStage_withSeminorms R1 i K hK hKU).continuous_of_isBounded
    (compactStage_withSeminorms (r := 3) hK)
  intro N
  refine ⟨{(N,a)},1,?_⟩
  simp only [Finset.sup_singleton,one_smul]
  exact le_refl _

/-- A genuine chart distribution acts continuously on the actual native target
compact stage through its proved coefficient readout. This is not an L2 embedding. -/
def targetStageDistribution (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
    (H : NativeHodgeTwoData A V) (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (slot : Unit ⊕ (Fin 2 → Fin A.dimension)) (T : ChartDistribution A.dimension 3) :
    actualTargetTestStage R0 Ra H i K →ₗ[ℝ] ℝ :=
  T.toLinearMap.comp ((stageInclusion (r := 3) hK).comp
    (targetStageCoefficientMap R0 Ra R2 H i K hK hKU slot))

theorem targetStageDistribution_continuous (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
    (H : NativeHodgeTwoData A V) (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (slot : Unit ⊕ (Fin 2 → Fin A.dimension)) (T : ChartDistribution A.dimension 3) :
    letI := actualTargetStageTopology R0 Ra R2 H i K hK hKU
    Continuous (targetStageDistribution R0 Ra R2 H i K hK hKU slot T) := by
  letI := actualTargetStageTopology R0 Ra R2 H i K hK hKU
  letI := compactStageTopology (r := 3) hK
  exact (T.continuous_on_stage hK).comp
    (actualTargetCoefficient_continuous R0 Ra R2 H i K hK hKU slot)

def sourceStageDistribution (R1 : NativeOrderedTensorData A V B 1)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (a : Fin A.dimension) (T : ChartDistribution A.dimension 3) :
    nativeChartStage R1.toNativeLinearTransport i K →ₗ[ℝ] ℝ :=
  T.toLinearMap.comp ((stageInclusion (r := 3) hK).comp
    (nativeCoefficientStageLinearMap R1 i
      (fun _ => EuclideanSpace.basisFun (Fin A.dimension) ℝ a) 1 K hK hKU))

theorem sourceStageDistribution_continuous (R1 : NativeOrderedTensorData A V B 1)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (a : Fin A.dimension) (T : ChartDistribution A.dimension 3) :
    letI := actualSourceStageTopology R1 i K hK hKU
    Continuous (sourceStageDistribution R1 i K hK hKU a T) := by
  letI := actualSourceStageTopology R1 i K hK hKU
  letI := compactStageTopology (r := 3) hK
  exact (T.continuous_on_stage hK).comp
    (actualSourceCoefficient_continuous R1 i K hK hKU a)

end NativeCompactTestStages
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactTestStages.stage_continuous_iff_finiteOrder
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactTestStages.contDiff_of_compact_inside
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactTestStages.selfDualCoefficientTest

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactTestStages.nativeCoefficientStageLinearMap

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactTestStages.targetStageCoefficientMap

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactTestStages.actualTargetJetSeminorm

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactTestStages.nativeChartStage_fixed_support

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactTestStages.actualTargetCoefficient_continuous

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactTestStages.actualSourceStage_withSeminorms

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactTestStages.actualSourceCoefficient_continuous

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactTestStages.targetStageDistribution_continuous

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactTestStages.sourceStageDistribution_continuous
