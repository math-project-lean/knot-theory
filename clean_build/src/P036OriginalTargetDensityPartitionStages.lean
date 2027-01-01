import P036OriginalTargetDensityPartitionMultiplier
import P036OriginalSmoothingProjection
import P036OriginalStageSupport
import KnotHolonomy.ContractRevision20261125.P003.P033OriginalGlobalCompactSupportGlue

/-! Finite decomposition of an actual original full-native compact core
into actual compact native chart stages. Ambient partition supports are
put inside projected compact neighborhoods. Taking the finite deck orbit
of each local compact set controls EVERY native lift of that support,
including all normal-axis fibres. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261021.OrbifoldScalarPartition
open KnotHolonomy.ContractRevision20261030.ActualFiniteOrbifoldPartition
open P036OriginalSmoothingProjection P036OriginalStageSupport
universe u v
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local notation "A" => originalNativeAtlas S

/-- Resolve the fixed existing private declaration's numeric name component.
The emitted proof term is the original imported constant itself. -/
elab "p036_originalProjectedPatch" : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    ((Lean.Name.num `_private.KnotHolonomy.ContractRevision20261125.P003.P033OriginalGlobalCompactSupportGlue 0) ++
      `KnotHolonomy.ContractRevision20261125.P003.P033OriginalGlobalCompactSupportGlue.projectedPatch_at)

/-- The original compiled no-L compact native neighborhood construction. -/
theorem originalProjectedPatch_at (y : Completion.Ambient d) :
    ∃ (i : OriginalNativeChart S) (Q : Set (Model 4)) (W : Set (Completion.Ambient d)),
      IsCompact Q ∧ Q ⊆ (A).domain i ∧ IsOpen W ∧ y ∈ W ∧ W ⊆ (A).projection i '' Q :=
  p036_originalProjectedPatch S y

variable (F : OriginalNativeChart S → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (R : NativeLinearTransport (originalNativeAtlas S) F)

/-- Compactly supported scalar multiplication gives a true chart stage;
projection fibres supply the missing lift support via the finite deck orbit. -/
def originalAmbientScalarStage
    (rho : Completion.Ambient d → ℝ)
    (hrho : AmbientOrbifoldSmooth S.bundle S.atlas rho) (hcompact : HasCompactSupport rho)
    (i : OriginalNativeChart S) (Q : Set (Model 4))
    (hQ : IsCompact Q) (hQU : Q ⊆ (A).domain i)
    (hsub : tsupport rho ⊆ (A).projection i '' Q) (s : NativeCompactCore.Core (originalNativeAtlas S) F R) :
    NativeCompactTestStages.nativeChartStage R i (deckOrbitSupport A i Q) := by
  refine ⟨originalAmbientScalarCore S F R rho hrho hcompact s, ?_⟩
  constructor
  · intro x hxQ
    by_cases hx : x ∈ (A).domain i
    · rw [originalAmbientScalarCore_on S F R rho hrho hcompact s i x hx]
      have hr : rho ((A).projection i x) = 0 := by
        by_contra hn
        obtain ⟨y,hy,hp⟩ := hsub (subset_closure hn)
        obtain ⟨g,hg⟩ := ((A).projection_fibres i y x (hQU hy) hx).mp hp
        exact hxQ (Set.mem_iUnion.mpr ⟨g,y,hy,hg⟩)
      rw [hr,zero_smul]
    · change originalAmbientScalarFamily S F R rho s i x = 0
      simp only [originalAmbientScalarFamily, if_neg hx]
  · intro j y hy hp
    rw [originalAmbientScalarCore_on S F R rho hrho hcompact s j y hy]
    have hr : rho ((A).projection j y) = 0 := by
      by_contra hn
      exact hp ((Set.image_mono (subset_deckOrbitSupport («A» := originalNativeAtlas S) i Q hQU))
        (hsub (subset_closure hn)))
    rw [hr,zero_smul]

@[simp] theorem originalAmbientScalarStage_value
    (rho : Completion.Ambient d → ℝ)
    (hrho : AmbientOrbifoldSmooth S.bundle S.atlas rho) (hcompact : HasCompactSupport rho)
    (i : OriginalNativeChart S) (Q : Set (Model 4))
    (hQ : IsCompact Q) (hQU : Q ⊆ (A).domain i)
    (hsub : tsupport rho ⊆ (A).projection i '' Q) (s : NativeCompactCore.Core (originalNativeAtlas S) F R) :
    (originalAmbientScalarStage S F R rho hrho hcompact i Q hQ hQU hsub s).val =
      originalAmbientScalarCore S F R rho hrho hcompact s := rfl

/-- The actual finite chart stage decomposition, with its scalar formula
retained so genuine Hodge-fixedness can be inherited without a new projection. -/
structure OriginalStageDecomposition (s : NativeCompactCore.Core (originalNativeAtlas S) F R) where
  Index : Type
  [finite : Fintype Index]
  chart : Index → OriginalNativeChart S
  compact : Index → Set (Model 4)
  isCompact : ∀ a, IsCompact (compact a)
  compact_subset : ∀ a, compact a ⊆ (A).domain (chart a)
  rho : Index → Completion.Ambient d → ℝ
  rho_smooth : ∀ a, AmbientOrbifoldSmooth S.bundle S.atlas (rho a)
  rho_compact : ∀ a, HasCompactSupport (rho a)
  stage : ∀ a, NativeCompactTestStages.nativeChartStage R (chart a) (compact a)
  stage_value : ∀ a i x, x ∈ (A).domain i →
    (stage a).val.val i x = rho a ((A).projection i x) • s.val i x
  core_sum : (∑ a, (stage a).val) = s

attribute [instance] OriginalStageDecomposition.finite

/-- Construct a finite actual native-chart decomposition from the existing
original full-orbifold partition. No chart-stage decomposition is assumed. -/
theorem exists_originalStageDecomposition (s : NativeCompactCore.Core (originalNativeAtlas S) F R) :
    Nonempty (OriginalStageDecomposition S F R s) := by
  classical
  letI := S.completion.ambientT2
  obtain ⟨C,hC,hCs⟩ := NativeCompactCore.core_compactlySupported s
  choose i Q W hQ hQU hW hy hWP using originalProjectedPatch_at S
  obtain ⟨ι,c,rho,I,U,hU,hCU,_hmeet,hsub,hcompact,hsmooth,hone⟩ :=
    exists_actualFiniteOrbifoldPartition S.bundle S.atlas W (fun y => (hW y).mem_nhds (hy y)) C hC
  let stage : ∀ a : ↥I, NativeCompactTestStages.nativeChartStage R
      (i (c a.val)) (deckOrbitSupport A (i (c a.val)) (Q (c a.val))) := fun a =>
    originalAmbientScalarStage S F R (rho a.val) (hsmooth a.val a.property)
      (hcompact a.val a.property) (i (c a.val)) (Q (c a.val)) (hQ (c a.val))
      (hQU (c a.val)) ((hsub a.val a.property).trans (hWP (c a.val))) s
  refine ⟨{
    Index := ↥I
    chart := fun a => i (c a.val)
    compact := fun a => deckOrbitSupport A (i (c a.val)) (Q (c a.val))
    isCompact := fun a => deckOrbitSupport_compact A _ _ (hQ (c a.val)) (hQU (c a.val))
    compact_subset := fun a => deckOrbitSupport_subset A _ _ (hQU (c a.val))
    rho := fun a => rho a.val
    rho_smooth := fun a => hsmooth a.val a.property
    rho_compact := fun a => hcompact a.val a.property
    stage := stage
    stage_value := ?_
    core_sum := ?_ }⟩
  · intro a j y hyj
    exact originalAmbientScalarCore_on S F R (rho a.val) (hsmooth a.val a.property)
      (hcompact a.val a.property) s j y hyj
  · apply NativeCompactCore.ext_on
    intro j y hyj
    have hsum : (∑ a : ↥I, (stage a).val).val j y =
        (∑ a : ↥I, (rho a.val) ((A).projection j y)) • s.val j y := by
      simp only [Submodule.coe_sum, Finset.sum_apply]
      simp only [stage, originalAmbientScalarStage_value,
        originalAmbientScalarCore_on S F R _ _ _ s j y hyj]
      exact Finset.sum_smul.symm
    rw [hsum]
    by_cases hp : (A).projection j y ∈ C
    · have h1 : (∑ a : ↥I, (rho a.val) ((A).projection j y)) = 1 := by
        have heq : (∑ a : ↥I, (rho a.val) ((A).projection j y)) =
            ∑ a ∈ I, (rho a) ((A).projection j y) := by
          apply Finset.sum_bij (fun a _ => a.val)
          · intro a _
            exact a.property
          · intro a _ b _ h
            exact Subtype.ext h
          · intro a ha
            exact ⟨⟨a,ha⟩, Finset.mem_univ _, rfl⟩
          · intro a _
            rfl
        exact heq.trans (hone ((A).projection j y) (hCU hp))
      rw [h1, one_smul]
    · rw [hCs j y hyj hp, smul_zero]

#print axioms originalAmbientScalarStage
#print axioms exists_originalStageDecomposition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
