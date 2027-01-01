import P029GlobalMaps

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
open Set Function Filter Manifold CategoryTheory
open scoped ContDiff Manifold Topology Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Boundary
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SC01 SC20Actual GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local notation "F" => SC01.Filled x d n
local notation "B" => Boundary x d n hn
local notation "IF" => (𝓡∂4)
local notation "IB" => 𝓘(ℝ,Fin 3 → ℝ)
local instance : ChartedSpace (Fin 3 → ℝ) B := actualBoundaryChartedSpace x d n hn
local instance : IsManifold IB ∞ B := actualBoundary_smoothAtlas x d n hn

abbrev nativeBoundary : SSet := (filledSmoothBoundaryPair x d n hn).left

def ambientSimplex (k : ℕ) (s : (nativeBoundary x d n hn) _⦋k⦌) :
    ((filledSmoothBoundaryPair x d n hn).right) _⦋k⦌ :=
  ((filledSmoothBoundaryPair x d n hn).hom.app (Opposite.op ⦋k⦌)) s

/-- Literal continuous lift of the unchanged native boundary-valued generator. -/
def simplex (k : ℕ) (s : (nativeBoundary x d n hn) _⦋k⦌) :
    (TopCat.toSSet.obj (TopCat.of B)) _⦋k⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of B) (Opposite.op ⦋k⦌)).symm
    ⟨fun w => ⟨(TopCat.toSSetObjEquiv (TopCat.of F) (Opposite.op ⦋k⦌)
      (ambientSimplex x d n hn k s).val) w, SC22.boundary_generator_mem x d n hn k s w⟩,
      (TopCat.toSSetObjEquiv (TopCat.of F) (Opposite.op ⦋k⦌)
        (ambientSimplex x d n hn k s).val).continuous.subtype_mk _⟩

@[simp] theorem simplex_point (k : ℕ) (s : (nativeBoundary x d n hn) _⦋k⦌)
    (w : Convexity.StdSimplex ℝ (Fin (k+1))) :
    ((TopCat.toSSetObjEquiv (TopCat.of B) (Opposite.op ⦋k⦌)
      (simplex x d n hn k s)) w).val =
    (TopCat.toSSetObjEquiv (TopCat.of F) (Opposite.op ⦋k⦌)
      (ambientSimplex x d n hn k s).val) w := by
  simp only [simplex,Equiv.apply_symm_apply]
  rfl

/-- The original boundary atlas is the three tangential coordinates of the
original filled chart at this very boundary point. -/
theorem boundary_chart_source (p q : B) :
    letI := capFilledChartedSpace x d n hn
    q ∈ (extChartAt IB p).source ↔ q.val ∈ (extChartAt IF p.val).source := by
  letI := capFilledChartedSpace x d n hn
  rfl

theorem boundary_chart_apply (p q : B)
    (hq : letI := capFilledChartedSpace x d n hn
      q.val ∈ (extChartAt IF p.val).source) :
    letI := capFilledChartedSpace x d n hn
    extChartAt IB p q = tangentialProjectCLM4 (extChartAt IF p.val q.val) := by
  letI := capFilledChartedSpace x d n hn
  funext i
  have hq' : q ∈ (actualBoundaryPartialChart x d n hn p).source := by
    change q.val ∈ (chartAt (EuclideanHalfSpace 4) p.val).source
    simpa only [extChartAt_source] using hq
  exact actualBoundaryPartialChart_forward x d n hn p q hq' i

/-- The native local-only smooth generator in the actual boundary has the
intrinsic three-dimensional SC20 neighborhood witness.  Its values are kept
literally, using the original ambient chart-change extension and projection. -/
theorem simplex_smooth (k : ℕ) (s : (nativeBoundary x d n hn) _⦋k⦌) :
    hasSmoothNeighborhood IB (Opposite.op ⦋k⦌) (simplex x d n hn k s) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro z
  obtain ⟨p,U,hU,hz,hsrc,G,hG,hread⟩ := (ambientSimplex x d n hn k s).property z
  let σ := TopCat.toSSetObjEquiv (TopCat.of B) (Opposite.op ⦋k⦌) (simplex x d n hn k s)
  have read : ∀ (w : Convexity.StdSimplex ℝ (Fin (k+1))),
      ∀ hw : (fun i => w.weights i) ∈ U,
      G (fun i => w.weights i) = extChartAt IF p (σ w).val := by
    intro w hw
    rw [simplex_point]
    exact hread w hw
  let q : B := σ z
  have hp : q.val ∈ (extChartAt IF p).source := by
    change (σ z).val ∈ _
    rw [simplex_point]
    exact hsrc z hz
  have hq : q.val ∈ (extChartAt IF q.val).source := by
    rw [extChartAt_source]
    exact mem_chart_source (EuclideanHalfSpace 4) q.val
  obtain ⟨A,T,hA,ha,hT,hchange⟩ := halfspace_chartChange_ambient_extension p q.val q.val hp hq
  let zc : Fin (k+1) → ℝ := fun i => z.weights i
  have hGa : G zc ∈ A := by
    rw [read z hz]
    exact ha
  let N : Set (Fin (k+1) → ℝ) := U ∩ G ⁻¹' A
  have hN : N ∈ 𝓝 zc :=
    Filter.inter_mem (hU.mem_nhds hz) ((hG zc hz).continuousAt (hA.mem_nhds hGa))
  let W := interior N
  have hzW : zc ∈ W := mem_interior_iff_mem_nhds.mpr hN
  refine ⟨q,W,isOpen_interior,hzW,?_,tangentialProjectCLM4 ∘ T ∘ G,?_,?_⟩
  · intro w hw
    have hwN := interior_subset hw
    apply (boundary_chart_source x d n hn q (σ w)).mpr
    apply (hchange (σ w).val ?_ ?_).1
    · rw [simplex_point]
      exact hsrc w hwN.1
    · rw [←read w hwN.1]
      exact hwN.2
  · intro a haW
    have haN := interior_subset haW
    exact tangentialProjectCLM4.contDiff.contMDiff.contMDiffAt.comp a
      (hT.contMDiff.contMDiffAt.comp a (hG a haN.1))
  · intro w hw
    have hwN := interior_subset hw
    have hpw : (σ w).val ∈ (extChartAt IF p).source := by
      rw [simplex_point]
      exact hsrc w hwN.1
    have hc := hchange (σ w).val hpw
      (show extChartAt IF p (σ w).val ∈ A by rw [←read w hwN.1]; exact hwN.2)
    change tangentialProjectCLM4 (T (G (fun i => w.weights i))) = extChartAt IB q (σ w)
    rw [read w hwN.1,hc.2,boundary_chart_apply x d n hn q (σ w) hc.1]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Boundary
