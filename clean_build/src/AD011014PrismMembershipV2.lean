import AD011014StaircaseV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Manifold Convexity
open scoped Topology ContDiff Manifold Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1014
open SC20Actual AD01Reentry1013
abbrev Prism (k : ℕ) := StdSimplex ℝ (Fin (k+1)) × Set.Icc (0:ℝ) 1
abbrev prismCoordinates {k : ℕ} (z : Prism k) : (Fin (k+1) → ℝ) × ℝ :=
  (fun j => z.1.weights j,z.2.val)
variable {Y : Type} [TopologicalSpace Y]
def prismSingular {k : ℕ} (h : C(Prism k,Y)) (i : Fin (k+1)) :
    (TopCat.toSSet.obj (TopCat.of Y)).obj (Opposite.op ⦋k+1⦌) :=
  (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋k+1⦌)).symm
    (h.comp ⟨stairPoint i,stairPoint_continuous i⟩)

theorem prismSingular_apply {k : ℕ} (h : C(Prism k,Y)) (i : Fin (k+1))
    (w : StdSimplex ℝ (Fin (k+2))) :
    (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋k+1⦌) (prismSingular h i)) w =
      h (stairPoint i w) := by
  simp only [prismSingular,Equiv.apply_symm_apply,ContinuousMap.comp_apply,ContinuousMap.coe_mk]

/-- Local full-native lifts of the actual homotopy near every point of Δ^k×I,
including time endpoints and simplex faces. -/
def nativePrismSmooth (A : NativeAtlasData Y) {k : ℕ} (h : C(Prism k,Y)) : Prop :=
  ∀ z : Prism k, ∃ c : A.Chart, ∃ U : Set ((Fin (k+1) → ℝ) × ℝ),
    IsOpen U ∧ prismCoordinates z ∈ U ∧
    ∃ F : ((Fin (k+1) → ℝ) × ℝ) → NativeE A.dimension,
      ContDiffOn ℝ ∞ F U ∧ MapsTo F U (A.domain c) ∧
      ∀ w : Prism k, prismCoordinates w ∈ U → A.projection c (F (prismCoordinates w)) = h w

theorem native_prism_membership (A : NativeAtlasData Y) {k : ℕ}
    (h : C(Prism k,Y)) (hh : nativePrismSmooth A h) (i : Fin (k+1)) :
    nativeSmooth A (Opposite.op ⦋k+1⦌) (prismSingular h i) := by
  intro z
  obtain ⟨c,U,hU,hz,F,hF,hFU,hFs⟩ := hh (stairPoint i z)
  refine ⟨c,(stairAmbient i) ⁻¹' U,hU.preimage (stairAmbient i).continuous,?_,
    F ∘ stairAmbient i,?_,?_,?_⟩
  · change stairAmbient i (fun j => z.weights j) ∈ U
    rwa [stairAmbient_readback]
  · exact hF.comp (stairAmbient i).contDiff.contDiffOn (fun _ h => h)
  · exact hFU.comp (fun _ h => h)
  · intro w hw
    change stairAmbient i (fun j => w.weights j) ∈ U at hw
    change A.projection c (F (stairAmbient i (fun j => w.weights j))) = _
    rw [stairAmbient_readback] at hw ⊢
    exact (hFs (stairPoint i w) hw).trans (prismSingular_apply h i w).symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H Y]
/-- Boundary-correct smooth homotopy: ambient target-chart extensions, not
an incorrect manifold-valued extension through its boundary. -/
def smoothPrismNeighborhood {k : ℕ} (h : C(Prism k,Y)) : Prop :=
  ∀ z : Prism k, ∃ p : Y, ∃ U : Set ((Fin (k+1) → ℝ) × ℝ),
    IsOpen U ∧ prismCoordinates z ∈ U ∧
    (∀ w : Prism k, prismCoordinates w ∈ U → h w ∈ (extChartAt I p).source) ∧
    ∃ F : ((Fin (k+1) → ℝ) × ℝ) → E,
      (∀ a ∈ U, ContMDiffAt 𝓘(ℝ,(Fin (k+1) → ℝ) × ℝ) 𝓘(ℝ,E) ∞ F a) ∧
      ∀ w : Prism k, prismCoordinates w ∈ U → F (prismCoordinates w) = extChartAt I p (h w)

theorem smooth_prism_membership {k : ℕ} (h : C(Prism k,Y))
    (hh : smoothPrismNeighborhood I h) (i : Fin (k+1)) :
    hasSmoothNeighborhood I (Opposite.op ⦋k+1⦌) (prismSingular h i) := by
  intro z
  obtain ⟨p,U,hU,hz,hsource,F,hF,hFs⟩ := hh (stairPoint i z)
  refine ⟨p,(stairAmbient i) ⁻¹' U,hU.preimage (stairAmbient i).continuous,?_,?_,
    F ∘ stairAmbient i,?_,?_⟩
  · change stairAmbient i (fun j => z.weights j) ∈ U
    rwa [stairAmbient_readback]
  · intro w hw
    rw [prismSingular_apply]
    apply hsource (stairPoint i w)
    change stairAmbient i (fun j => w.weights j) ∈ U at hw
    rwa [stairAmbient_readback] at hw
  · intro a ha
    exact (hF (stairAmbient i a) ha).comp a (stairAmbient i).contMDiffAt
  · intro w hw
    change stairAmbient i (fun j => w.weights j) ∈ U at hw
    change F (stairAmbient i (fun j => w.weights j)) = _
    rw [stairAmbient_readback] at hw ⊢
    rw [hFs (stairPoint i w) hw,prismSingular_apply]
#print axioms native_prism_membership
#print axioms smooth_prism_membership
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1014
