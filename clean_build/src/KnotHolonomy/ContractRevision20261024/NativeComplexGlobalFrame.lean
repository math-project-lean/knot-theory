import KnotHolonomy.ContractRevision20261024.NativeCovariantLocalization
import KnotHolonomy.ContractRevision20261024.NativeComplexBundleRealStructure

/-!
Global smooth sections whose germs are the unit local frames of the
original complex line atlas.  The construction uses genuine scalar bumps
and does not assume that the line bundle has a global nonvanishing frame.
Each chosen section is used only near its own specified base point.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeComplexGlobalFrame
open NativeCovariantLocalization

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)]
  [∀ p, NormedSpace ℂ (V p)]
  [TopologicalSpace (TotalSpace ℂ V)] [FiberBundle ℂ V]
  [VectorBundle ℂ ℂ V]

def lineCoordinates (x : M) : V x ≃L[ℂ] ℂ :=
  VectorBundle.continuousLinearEquivAt ℂ ℂ V x

def lineUnit (x : M) : V x := (lineCoordinates (V := V) x).symm 1

theorem lineCoordinates_unit (x : M) :
    lineCoordinates (V := V) x (lineUnit (V := V) x) = 1 :=
  (lineCoordinates (V := V) x).apply_symm_apply 1

theorem lineUnit_generates (x : M) (v : V x) :
    lineCoordinates (V := V) x v • lineUnit (V := V) x = v := by
  apply (lineCoordinates (V := V) x).injective
  rw [map_smul, lineCoordinates_unit]
  simp only [smul_eq_mul, mul_one]

variable [∀ p, NormedSpace ℝ (V p)] [VectorBundle ℝ ℂ V]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [ContMDiffVectorBundle ∞ ℂ V I]

def smoothFrame (x : M) : ∀ p, V p :=
  Classical.choose (exists_smooth_section_extend_germ I (F := ℂ) (lineUnit (V := V) x))

theorem smoothFrame_contMDiff (x : M) :
    ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (T% (smoothFrame I (V := V) x)) :=
  (Classical.choose_spec (exists_smooth_section_extend_germ I (F := ℂ)
    (lineUnit (V := V) x))).1

theorem smoothFrame_extend_germ (x : M) :
    ∀ᶠ p in 𝓝 x, smoothFrame I (V := V) x p =
      FiberBundle.extend ℂ (lineUnit (V := V) x) p :=
  (Classical.choose_spec (exists_smooth_section_extend_germ I (F := ℂ)
    (lineUnit (V := V) x))).2

theorem smoothFrame_value (x : M) :
    smoothFrame I (V := V) x x = lineUnit (V := V) x := by
  simpa using (smoothFrame_extend_germ I (V := V) x).self_of_nhds

theorem smoothFrame_trivialization_germ (x : M) :
    ∀ᶠ p in 𝓝 x, smoothFrame I (V := V) x p =
      (trivializationAt ℂ V x).symmL ℂ p 1 := by
  let e := trivializationAt ℂ V x
  have he : e.baseSet ∈ 𝓝 x :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt ℂ V x)
  filter_upwards [smoothFrame_extend_germ I (V := V) x, he] with p hp hpE
  rw [hp]
  have hu : (e (⟨x, lineUnit (V := V) x⟩ : TotalSpace ℂ V)).2 = 1 := by
    rw [← VectorBundle.continuousLinearEquivAt_apply ℂ ℂ V x]
    exact lineCoordinates_unit (V := V) x
  change e.symm p ((e ⟨x, lineUnit (V := V) x⟩).2) = e.symmL ℂ p 1
  rw [hu, Trivialization.symmL_apply e hpE]

def localCoefficient (x : M) (s : ∀ p, V p) (p : M) : ℂ :=
  (trivializationAt ℂ V x).continuousLinearMapAt ℂ p (s p)

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
theorem localCoefficient_smooth (x : M) {s : ∀ p, V p}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (T% s)) :
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (localCoefficient (V := V) x s)
      (trivializationAt ℂ V x).baseSet := by
  let e := trivializationAt ℂ V x
  have h := (e.contMDiffOn_section_baseSet_iff (IB := I)).mp hs.contMDiffOn
  apply h.congr
  intro p hp
  exact Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hp (s p)

theorem smoothFrame_representation_germ (x : M) (s : ∀ p, V p) :
    ∀ᶠ p in 𝓝 x, s p = localCoefficient (V := V) x s p • smoothFrame I (V := V) x p := by
  let e := trivializationAt ℂ V x
  have he : e.baseSet ∈ 𝓝 x :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt ℂ V x)
  filter_upwards [smoothFrame_trivialization_germ I (V := V) x, he] with p hp hpE
  rw [hp]
  change s p = e.continuousLinearMapAt ℂ p (s p) • e.symmL ℂ p 1
  rw [← map_smul, smul_eq_mul, mul_one, e.symmL_continuousLinearMapAt hpE]

theorem complexLinearMap_eq_of_smoothFrame (x : M) {L L' : V x →L[ℂ] ℂ}
    (h : L (smoothFrame I (V := V) x x) = L' (smoothFrame I (V := V) x x)) : L = L' := by
  apply ContinuousLinearMap.ext
  intro v
  rw [smoothFrame_value] at h
  calc
    L v = L (lineCoordinates (V := V) x v • lineUnit (V := V) x) :=
      congrArg L (lineUnit_generates (V := V) x v).symm
    _ = lineCoordinates (V := V) x v • L (lineUnit (V := V) x) := L.map_smul _ _
    _ = lineCoordinates (V := V) x v • L' (lineUnit (V := V) x) := by rw [h]
    _ = L' (lineCoordinates (V := V) x v • lineUnit (V := V) x) := (L'.map_smul _ _).symm
    _ = L' v := congrArg L' (lineUnit_generates (V := V) x v)

end KnotHolonomy.ContractRevision20261024.NativeComplexGlobalFrame
