import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.BumpFunction

/-!
Localize a genuine smooth bundle section by an actual scalar bump.  The
result agrees with the original section as a germ.  Consequently the
given native covariant derivative, whose smoothness is specified on
global sections, is smooth on every open set where a section is smooth.
The operator, bundle atlas and total-space topology are unchanged.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeCovariantLocalization

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ p, TopologicalSpace (V p)] [∀ p, AddCommGroup (V p)]
  [∀ p, Module ℝ (V p)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- The same bump construction for a function into a fixed real vector space. -/
theorem exists_smooth_function_germ_on_open
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set M} (hU : IsOpen U) {f : M → G}
    (hf : ContMDiffOn I 𝓘(ℝ, G) ∞ f U) {x : M} (hx : x ∈ U) :
    ∃ g : M → G, ContMDiff I 𝓘(ℝ, G) ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨b, _, hb⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp (hU.mem_nhds hx)
  refine ⟨(fun p => b p • f p), ?_, ?_⟩
  · apply contMDiff_of_contMDiffOn_union_of_isOpen
      (b.contMDiff.contMDiffOn.smul hf) ?_ ?_ hU
      (isOpen_compl_iff.mpr (isClosed_tsupport (b : M → ℝ)))
    · apply (contMDiff_const (c := (0 : G))).contMDiffOn.congr
      intro p hp
      change b p • f p = (0 : G)
      rw [show b p = 0 from image_eq_zero_of_notMem_tsupport hp, zero_smul]
    · exact Set.compl_subset_iff_union.mp (Set.compl_subset_compl.mpr hb)
  · filter_upwards [b.eventuallyEq_one] with p hp
    simp only [Pi.one_apply] at hp
    rw [hp, one_smul]

/-- An actual smooth bump globalizes a smooth section without changing its germ. -/
theorem exists_smooth_section_germ_on_open {U : Set M} (hU : IsOpen U)
    {s : ∀ p, V p} (hs : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% s) U)
    {x : M} (hx : x ∈ U) :
    ∃ t : ∀ p, V p, ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% t) ∧
      (∀ᶠ p in 𝓝 x, t p = s p) := by
  obtain ⟨b, _, hb⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp (hU.mem_nhds hx)
  refine ⟨(fun p => b p • s p), ?_, ?_⟩
  · exact ContMDiffOn.smul_section_of_tsupport b.contMDiff.contMDiffOn hU hb hs
  · filter_upwards [b.eventuallyEq_one] with p hp
    simp only [Pi.one_apply] at hp
    rw [hp, one_smul]

/-- Global smooth extensions through any prescribed fibre value, with the
same canonical local-extension germ as the original bundle atlas. -/
theorem exists_smooth_section_extend_germ [ContMDiffVectorBundle ∞ F V I]
    {x : M} (v : V x) :
    ∃ t : ∀ p, V p, ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% t) ∧
      (∀ᶠ p in 𝓝 x, t p = FiberBundle.extend F v p) := by
  obtain ⟨U, hUx, hUs⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I F v
  obtain ⟨W, hWU, hW, hxW⟩ := mem_nhds_iff.mp hUx
  exact exists_smooth_section_germ_on_open I hW (hUs.mono hWU) hxW

/-- The globalization supplies the original fibre value exactly. -/
theorem exists_smooth_section_value [ContMDiffVectorBundle ∞ F V I]
    {x : M} (v : V x) :
    ∃ t : ∀ p, V p, ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% t) ∧ t x = v := by
  obtain ⟨t, ht, he⟩ := exists_smooth_section_extend_germ I (F := F) v
  exact ⟨t, ht, by simpa using he.self_of_nhds⟩

variable [∀ p, IsTopologicalAddGroup (V p)] [∀ p, ContinuousSMul ℝ (V p)]

/-- A globally smooth native connection is locally smooth on the same
section, by its proved locality and a genuine smooth global extension. -/
theorem covariant_contMDiffOn_of_global
    (b : CovariantDerivative I F V) [b.ContMDiffCovariantDerivative ∞]
    {U : Set M} (hU : IsOpen U) {s : ∀ p, V p}
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% s) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun p => (⟨p, b s p⟩ : TotalSpace (E →L[ℝ] F)
        (fun q => TangentSpace I q →L[ℝ] V q))) U := by
  let : ContMDiffCovariantDerivativeOn F ∞ (↑b) Set.univ :=
    CovariantDerivative.ContMDiffCovariantDerivative.contMDiff
  intro x hx
  obtain ⟨t, ht, he⟩ := exists_smooth_section_germ_on_open I hU hs hx
  have hbt : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun p => (⟨p, b t p⟩ : TotalSpace (E →L[ℝ] F)
        (fun q => TangentSpace I q →L[ℝ] V q))) := by
    apply contMDiffOn_univ.mp
    exact ContMDiffCovariantDerivativeOn.contMDiff (by simpa using ht.contMDiffOn)
  have he' : ∀ᶠ p in 𝓝 x, b s p = b t p := by
    filter_upwards [he.eventually_nhds, hU.mem_nhds hx] with p hp hpU
    exact b.isCovariantDerivativeOn.congr_of_eventuallyEq
      ((hs.contMDiffAt (hU.mem_nhds hpU)).mdifferentiableAt (by simp))
      ((ht p).mdifferentiableAt (by simp)) (s := Set.univ) (by simp)
      (hp.mono fun q hq => hq.symm)
  exact ((hbt x).congr_of_eventuallyEq (he'.mono fun p hp =>
    congrArg (fun z : TangentSpace I p →L[ℝ] V p =>
      (⟨p, z⟩ : TotalSpace (E →L[ℝ] F) (fun q => TangentSpace I q →L[ℝ] V q))) hp)).contMDiffWithinAt

end KnotHolonomy.ContractRevision20261024.NativeCovariantLocalization
