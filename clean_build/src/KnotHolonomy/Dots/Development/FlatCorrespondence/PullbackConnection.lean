import KnotHolonomy.Dots.Development.FlatCorrespondence.BundleConnection
import Mathlib.Geometry.Manifold.VectorBundle.Pullback

/-!
# Native pullback of the constructed flat-core connection

The carrier is Mathlib's actual smooth pullback bundle f *ᵖ Z.Fiber. Its native
connection is constructed by actual derivatives of the pulled-back flat charts;
the native additivity and Leibniz laws are proved. No replacement bundle core,
global trivialization, or pullback-connection certificate is introduced.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff
open Set Topology Bundle Filter
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {HN : Type*} [TopologicalSpace HN] (J : ModelWithCorners ℝ V HN)
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} (Z : VectorBundleCore ℝ M F ι) [Z.IsContMDiff I ∞]
  (f : ContMDiffMap J I N M ∞)

attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul
local instance pullbackFlatFiber_addCommGroup (x : N) : AddCommGroup (((f : N → M) *ᵖ Z.Fiber) x) :=
  inferInstanceAs (AddCommGroup (Z.Fiber (f x)))
local instance pullbackFlatFiber_topologicalAddGroup (x : N) :
    IsTopologicalAddGroup (((f : N → M) *ᵖ Z.Fiber) x) :=
  inferInstanceAs (IsTopologicalAddGroup (Z.Fiber (f x)))
local instance pullbackFlatFiber_continuousSMul (x : N) :
    ContinuousSMul ℝ (((f : N → M) *ᵖ Z.Fiber) x) :=
  inferInstanceAs (ContinuousSMul ℝ (Z.Fiber (f x)))
local instance pullbackSourceTriv_memAtlas (i : ι) : MemTrivializationAtlas (Z.localTriv i) :=
  ⟨⟨i, rfl⟩⟩
local instance pullbackFlatTriv_memAtlas (i : ι) : MemTrivializationAtlas ((Z.localTriv i).pullback f) :=
  ⟨⟨Z.localTriv i, inferInstance, rfl⟩⟩

/-- Actual coordinate of an actual section of the native pullback bundle. -/
def pullbackSectionCoordinate (i : ι) (σ : (x : N) → ((f : N → M) *ᵖ Z.Fiber) x) (x : N) : F :=
  (((Z.localTriv i).pullback f)
    (⟨x, σ x⟩ : TotalSpace F ((f : N → M) *ᵖ Z.Fiber))).2

@[simp] theorem pullbackSectionCoordinate_apply (i : ι)
    (σ : (x : N) → ((f : N → M) *ᵖ Z.Fiber) x) (x : N) :
    pullbackSectionCoordinate I J Z f i σ x =
      Z.coordChange (Z.indexAt (f x)) i (f x) (show F from σ x) := rfl

@[simp] theorem pullbackSectionCoordinate_indexAt
    (σ : (x : N) → ((f : N → M) *ᵖ Z.Fiber) x) (x : N) :
    pullbackSectionCoordinate I J Z f (Z.indexAt (f x)) σ x = (show F from σ x) :=
  Z.coordChange_self _ _ (Z.mem_baseSet_at (f x)) _

theorem pullbackSectionCoordinate_add (i : ι)
    (σ τ : (x : N) → ((f : N → M) *ᵖ Z.Fiber) x) :
    pullbackSectionCoordinate I J Z f i (σ + τ) =
      pullbackSectionCoordinate I J Z f i σ + pullbackSectionCoordinate I J Z f i τ := by
  funext x
  exact map_add (Z.coordChange (Z.indexAt (f x)) i (f x)) _ _

theorem pullbackSectionCoordinate_smul (i : ι) (a : N → ℝ)
    (σ : (x : N) → ((f : N → M) *ᵖ Z.Fiber) x) :
    pullbackSectionCoordinate I J Z f i (a • σ) = a • pullbackSectionCoordinate I J Z f i σ := by
  funext x
  exact map_smul (Z.coordChange (Z.indexAt (f x)) i (f x)) _ _

/-- Native pullback-section differentiability gives actual preferred coordinate differentiability. -/
theorem pullbackSectionCoordinate_preferred_mdifferentiable
    (σ : (x : N) → ((f : N → M) *ᵖ Z.Fiber) x) (x : N)
    (hσ : MDifferentiableAt J (J.prod 𝓘(ℝ, F))
      (fun y => (⟨y, σ y⟩ : TotalSpace F ((f : N → M) *ᵖ Z.Fiber))) x) :
    MDifferentiableAt J 𝓘(ℝ, F) (pullbackSectionCoordinate I J Z f (Z.indexAt (f x)) σ) x :=
  (((Z.localTriv (Z.indexAt (f x))).pullback f).mdifferentiableAt_section_iff J σ
    (Z.mem_baseSet_at (f x))).mp hσ

/-- The genuine native connection on the existing native smooth pullback bundle. -/
def pullbackCoreConnection : CovariantDerivative J F ((f : N → M) *ᵖ Z.Fiber) where
  toFun σ x := mvfderiv J (pullbackSectionCoordinate I J Z f (Z.indexAt (f x)) σ) x
  isCovariantDerivativeOnUniv := {
    add := by
      intro σ τ x hσ hτ _
      change mvfderiv J (pullbackSectionCoordinate I J Z f (Z.indexAt (f x)) (σ + τ)) x = _
      rw [pullbackSectionCoordinate_add]
      exact mvfderiv_add (pullbackSectionCoordinate_preferred_mdifferentiable I J Z f σ x hσ)
        (pullbackSectionCoordinate_preferred_mdifferentiable I J Z f τ x hτ)
    leibniz := by
      intro σ a x hσ ha _
      change mvfderiv J (pullbackSectionCoordinate I J Z f (Z.indexAt (f x)) (a • σ)) x = _
      rw [pullbackSectionCoordinate_smul,
        mvfderiv_smul ha (pullbackSectionCoordinate_preferred_mdifferentiable I J Z f σ x hσ),
        pullbackSectionCoordinate_indexAt]
      }

/-- Literal tangent pullback of a genuine bundle-valued one-form. -/
def pullbackBundleForm (B : (x : M) → TangentSpace I x →L[ℝ] Z.Fiber x) :
    (x : N) → TangentSpace J x →L[ℝ] ((f : N → M) *ᵖ Z.Fiber) x :=
  fun x => (B (f x)).comp (mfderiv J I f x)

/-- Native derivative naturality on actual pulled-back sections, derived by the
actual manifold chain rule with its actual differentiability hypothesis. -/
theorem pullbackCoreConnection_section
    (σ : (x : M) → Z.Fiber x) (x : N)
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, σ y⟩ : Z.TotalSpace)) (f x)) :
    pullbackCoreConnection I J Z f (fun y => σ (f y)) x =
      pullbackBundleForm I J Z f (coreChartConnection I Z σ) x := by
  change mvfderiv J ((sectionCoordinate Z (Z.indexAt (f x)) σ) ∘ f) x = _
  rw [mvfderiv_comp x (sectionCoordinate_preferred_mdifferentiable I Z σ (f x) hσ)
    (f.contMDiff.mdifferentiable (by simp) x)]
  rfl

/-- The existing constant overlap germ pulls back along the actual continuous map. -/
theorem pullbackFlatTransition_eventually_eq
    (hZ : ∀ (i j : ι) (x : M), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x)
    (i j : ι) {x : N} (hx : f x ∈ Z.baseSet i ∩ Z.baseSet j) :
    ∀ᶠ y in 𝓝 x, Z.coordChange i j (f y) = Z.coordChange i j (f x) :=
  f.contMDiff.continuous.continuousAt.preimage_mem_nhds (hZ i j (f x) hx)

/-- Actual native chart independence for differentiable pullback-bundle sections. -/
theorem pullbackCoreConnection_in_chart
    (hZ : ∀ (i j : ι) (x : M), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x)
    (σ : (x : N) → ((f : N → M) *ᵖ Z.Fiber) x) {x : N} (i : ι) (hx : f x ∈ Z.baseSet i)
    (hσ : MDifferentiableAt J (J.prod 𝓘(ℝ, F))
      (fun y => (⟨y, σ y⟩ : TotalSpace F ((f : N → M) *ᵖ Z.Fiber))) x) :
    (Z.coordChange (Z.indexAt (f x)) i (f x)).comp (pullbackCoreConnection I J Z f σ x) =
      mvfderiv J (pullbackSectionCoordinate I J Z f i σ) x := by
  have he : pullbackSectionCoordinate I J Z f i σ =ᶠ[𝓝 x]
      (fun y => Z.coordChange (Z.indexAt (f x)) i (f x)
        (pullbackSectionCoordinate I J Z f (Z.indexAt (f x)) σ y)) := by
    filter_upwards [pullbackFlatTransition_eventually_eq I J Z f hZ (Z.indexAt (f x)) i
      ⟨Z.mem_baseSet_at (f x), hx⟩,
      f.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (((Z.isOpen_baseSet (Z.indexAt (f x))).inter (Z.isOpen_baseSet i)).mem_nhds
          ⟨Z.mem_baseSet_at (f x), hx⟩)] with y hy hyU
    change Z.coordChange (Z.indexAt (f y)) i (f y) (show F from σ y) =
      Z.coordChange (Z.indexAt (f x)) i (f x)
        (Z.coordChange (Z.indexAt (f y)) (Z.indexAt (f x)) (f y) (show F from σ y))
    rw [← hy, Z.coordChange_comp (Z.indexAt (f y)) (Z.indexAt (f x)) i (f y)
      ⟨⟨Z.mem_baseSet_at (f y), hyU.1⟩, hyU.2⟩]
  rw [mvfderiv_eq_of_eventuallyEq J he,
    clm_mvfderiv_comp J _ (pullbackSectionCoordinate_preferred_mdifferentiable I J Z f σ x hσ)]
  rfl

end KnotHolonomy.Dots.Development.FlatCorrespondence
