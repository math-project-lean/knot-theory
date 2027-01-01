import Mathlib.Topology.Separation.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026GG28Locality

open Set Filter
open scoped Topology ContDiff

/-- A continuous map that agrees on a dense set with one of finitely many
continuous maps agrees everywhere with one of them.  This is applied to the
value-and-first-derivative pair, not just to a value on a fixed axis. -/
theorem finite_branch_cover_of_dense
    {I X Y : Type*} [Finite I] [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (g : I → X → Y) (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (R : Set X) (hR : Dense R) (regular : ∀ x ∈ R, ∃ i, f x = g i x) :
    ∀ x, ∃ i, f x = g i x := by
  have closed : IsClosed {x | ∃ i, f x = g i x} := by
    have h := isClosed_iUnion_of_finite (fun i => isClosed_eq hf (hg i))
    simpa only [Set.mem_iUnion, Set.ofPred_exists] using h
  have sub : R ⊆ {x | ∃ i, f x = g i x} := regular
  have all := closure_minimal sub closed
  intro x
  apply all
  rw [hR.closure_eq]
  trivial

/-- At a point where the finitely many branches have distinct values, a
continuous branch choice is locally one fixed branch. -/
theorem finite_branch_locally_unique
    {I X Y : Type*} [Finite I] [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (g : I → X → Y) (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (cover : ∀ x, ∃ i, f x = g i x) (x₀ : X)
    (separate : Function.Injective (fun i => g i x₀)) :
    ∃ i, f =ᶠ[𝓝 x₀] g i := by
  obtain ⟨i, hi⟩ := cover x₀
  have avoid : ∀ j, ∀ᶠ x in 𝓝 x₀, j ≠ i → f x ≠ g j x := by
    intro j
    by_cases hji : j = i
    · exact Filter.Eventually.of_forall (fun _ h => (h hji).elim)
    · have hn : f x₀ ≠ g j x₀ := by
        intro h
        exact hji (separate (h.symm.trans hi))
      have near : ∀ᶠ x in 𝓝 x₀, f x ≠ g j x :=
        (isClosed_eq hf (hg j)).isOpen_compl.mem_nhds hn
      exact near.mono (fun _ h _ => h)
  have near : ∀ᶠ x in 𝓝 x₀, ∀ j, j ≠ i → f x ≠ g j x :=
    Filter.eventually_all.mpr avoid
  refine ⟨i, near.mono ?_⟩
  intro x hx
  obtain ⟨j, hj⟩ := cover x
  by_cases hji : j = i
  · simpa [hji] using hj
  · exact (hx j hji hj).elim

/-- The exact extension step used for a smooth lift of a finite native cover:
off-axis local equality yields a dense first-jet cover, and distinct first jets
at the axis force one actual deck map on a full neighbourhood. -/
theorem finite_branch_locality_of_dense
    {I X Y : Type*} [Finite I] [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (g : I → X → Y) (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (R : Set X) (hR : Dense R) (regular : ∀ x ∈ R, ∃ i, f x = g i x)
    (x₀ : X) (separate : Function.Injective (fun i => g i x₀)) :
    ∃ i, f =ᶠ[𝓝 x₀] g i :=
  finite_branch_locally_unique f g hf hg
    (finite_branch_cover_of_dense f g hf hg R hR regular) x₀ separate


/-- On an open smooth source, finite branches with distinct regular values and
pairwise distinct first jets cannot switch, even at singular points. -/
theorem smooth_finite_branch_locality
    {I E F : Type*} [Finite I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set E) (oU : IsOpen U) (f : E → F) (g : I → E → F)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) U)
    (cover : ∀ x ∈ U, ∃ i, f x = g i x)
    (R : Set U) (dense : Dense R)
    (regularSeparated : ∀ x ∈ R, Function.Injective (fun i => g i x.val))
    (x₀ : E) (hx₀ : x₀ ∈ U)
    (jetSeparated : Function.Injective
      (fun i => (g i x₀, fderiv ℝ (g i) x₀))) :
    ∃ i, f =ᶠ[𝓝 x₀] g i := by
  have cF : Continuous (fun x : U => f x.val) := hf.continuousOn.restrict
  have cG : ∀ i, Continuous (fun x : U => g i x.val) :=
    fun i => (hg i).continuousOn.restrict
  have cCover : ∀ x : U, ∃ i, f x.val = g i x.val :=
    fun x => cover x.val x.property
  have regularJet : ∀ x ∈ R, ∃ i,
      (f x.val, fderiv ℝ f x.val) = (g i x.val, fderiv ℝ (g i) x.val) := by
    intro x hx
    obtain ⟨i, near⟩ := finite_branch_locally_unique
      (fun x : U => f x.val) (fun i x => g i x.val)
      cF cG cCover x (regularSeparated x hx)
    have near' : f =ᶠ[𝓝 x.val] g i := by
      have h := (eventually_nhds_subtype_iff U x (fun y => f y = g i y)).mp near
      rwa [oU.nhdsWithin_eq x.property] at h
    exact ⟨i, Prod.ext near'.self_of_nhds (near'.fderiv_eq (𝕜 := ℝ))⟩
  have cJF : Continuous (fun x : U => (f x.val, fderiv ℝ f x.val)) :=
    cF.prodMk (hf.continuousOn_fderiv_of_isOpen oU (by simp)).restrict
  have cJG : ∀ i, Continuous
      (fun x : U => (g i x.val, fderiv ℝ (g i) x.val)) :=
    fun i => (cG i).prodMk ((hg i).continuousOn_fderiv_of_isOpen oU (by simp)).restrict
  obtain ⟨i, near⟩ := finite_branch_locality_of_dense
    (fun x : U => (f x.val, fderiv ℝ f x.val))
    (fun i x => (g i x.val, fderiv ℝ (g i) x.val)) cJF cJG
    R dense regularJet ⟨x₀, hx₀⟩ jetSeparated
  refine ⟨i, ?_⟩
  have h := (eventually_nhds_subtype_iff U ⟨x₀, hx₀⟩ (fun y => f y = g i y)).mp
    (near.mono (fun _ h => congrArg Prod.fst h))
  rwa [oU.nhdsWithin_eq hx₀] at h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026GG28Locality
