import TE09PlateauCover
import TE09LocalAnalysis
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold IsManifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
  {E : M → Type v} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]

/-- A chart of the given bundle, retaining the actual base and actual fibers.
Values of `frame` outside the chart are only a total-function extension. -/
structure BundleChart (E : M → Type v) [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] where
  base : OpenPartialHomeomorph M Plane
  base_smooth : base ∈ maximalAtlas 𝓘(ℝ, Plane) ∞ M
  frame : ∀ y, E y ≃ₗ[ℝ] Plane

namespace BundleChart
variable (a b : BundleChart E)

def coefficient (s : ∀ y, E y) (u : Plane) : Plane :=
  a.frame (a.base.symm u) (s (a.base.symm u))

/-- The actual fiber-coordinate change from `b` to `a` at the same base point. -/
def change (y : M) : Plane ≃L[ℝ] Plane :=
  ((b.frame y).symm.trans (a.frame y)).toContinuousLinearEquiv

@[simp] theorem change_apply (y : M) (v : Plane) :
    a.change b y v = a.frame y ((b.frame y).symm v) := rfl

@[simp] theorem change_self (y : M) : a.change a y = ContinuousLinearEquiv.refl ℝ Plane := by
  apply ContinuousLinearEquiv.ext
  funext v
  exact (a.frame y).apply_symm_apply v

def overlap : Set Plane := a.base.target ∩ a.base.symm ⁻¹' b.base.source

theorem overlap_open : IsOpen (a.overlap b) := by
  exact a.base.symm.isOpen_inter_preimage b.base.open_source

theorem base_inverse_smooth :
    ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ a.base.symm a.base.target :=
  contMDiffOn_symm_of_mem_maximalAtlas a.base_smooth

theorem scalar_coefficient_smooth (χ : M → ℝ)
    (hχ : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ χ) :
    ContDiffOn ℝ ∞ (χ ∘ a.base.symm) a.base.target := by
  exact (hχ.comp_contMDiffOn a.base_inverse_smooth).contDiffOn

@[simp] theorem coefficient_zero : a.coefficient (fun y => (0 : E y)) = 0 := by
  funext u
  exact (a.frame _).map_zero

@[simp] theorem coefficient_add (s t : ∀ y, E y) :
    a.coefficient (fun y => s y + t y) = a.coefficient s + a.coefficient t := by
  funext u
  exact (a.frame _).map_add _ _

/-- Supported fiber translation of the original section in the original bundle. -/
def translate (χ : M → ℝ) (v : Plane) (s : ∀ y, E y) : ∀ y, E y :=
  fun y => s y + χ y • (a.frame y).symm v

/-- In a second actual chart the perturbation is a linear function of its parameter. -/
def perturbationCoefficient (χ : M → ℝ) (u : Plane) : Plane →L[ℝ] Plane :=
  χ (a.base.symm u) • (a.change b (a.base.symm u) : Plane →L[ℝ] Plane)

theorem coefficient_translate (χ : M → ℝ) (v : Plane) (s : ∀ y, E y) :
    a.coefficient (b.translate χ v s) =
      fun u => a.coefficient s u + a.perturbationCoefficient b χ u v := by
  funext u
  simp only [coefficient, translate, LinearEquiv.map_add, LinearEquiv.map_smul,
    perturbationCoefficient, smul_apply, ContinuousLinearEquiv.coe_coe, change_apply]

theorem coefficient_own_translate (χ : M → ℝ) (v : Plane) (s : ∀ y, E y) :
    a.coefficient (a.translate χ v s) =
      fun u => a.coefficient s u + χ (a.base.symm u) • v := by
  funext u
  simp only [coefficient, translate, LinearEquiv.map_add, LinearEquiv.map_smul,
    LinearEquiv.apply_symm_apply]

@[simp] theorem translate_zero (χ : M → ℝ) (s : ∀ y, E y) :
    a.translate χ 0 s = s := by
  funext y
  simp [translate]

end BundleChart

/-- An atlas of the supplied smooth oriented rank-two bundle. The fields
are ordinary atlas compatibility, never transversality or a desired section. -/
structure OrientedBundleAtlas (E : M → Type v) [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] where
  Index : Type w
  chart : Index → BundleChart E
  cover : univ ⊆ ⋃ i, (chart i).base.source
  frame_change_smooth : ∀ i j, ContDiffOn ℝ ∞
    (fun u => ((chart i).change (chart j) ((chart i).base.symm u) : Plane →L[ℝ] Plane))
    ((chart i).overlap (chart j))
  frame_change_positive : ∀ i j y, y ∈ (chart i).base.source → y ∈ (chart j).base.source →
    0 < ((chart i).change (chart j) y : Plane →L[ℝ] Plane).det
  base_change_positive : ∀ i j u, u ∈ (chart i).overlap (chart j) →
    0 < (fderiv ℝ ((chart j).base ∘ (chart i).base.symm) u).det

namespace OrientedBundleAtlas
variable (A : OrientedBundleAtlas E)

def Smooth (s : ∀ y, E y) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ ((A.chart i).coefficient s) (A.chart i).base.target

def RegularOn (s : ∀ y, E y) (K : Set M) : Prop :=
  ∀ i y, y ∈ K → y ∈ (A.chart i).base.source → s y = 0 →
    Bijective (fderiv ℝ ((A.chart i).coefficient s) ((A.chart i).base y))

def openCover : GC10Shared1082.OpenCover M univ A.Index :=
  ⟨fun i => (A.chart i).base.source, fun i => (A.chart i).base.open_source, A.cover⟩

theorem smooth_zero : A.Smooth (fun y => (0 : E y)) := by
  intro i
  rw [BundleChart.coefficient_zero]
  exact contDiffOn_const

theorem smooth_add {s t : ∀ y, E y} (hs : A.Smooth s) (ht : A.Smooth t) :
    A.Smooth (fun y => s y + t y) := by
  intro i
  rw [BundleChart.coefficient_add]
  exact (hs i).add (ht i)

end OrientedBundleAtlas
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
