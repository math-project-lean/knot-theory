import P013BoundaryChartChange
import P013ActualLocalAdmissible
import SC01ActualLocalForms

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

open Set Function Manifold Topology Filter CategoryTheory Opposite
open scoped ContDiff Manifold Topology Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023OpenSmooth
open SC20Actual

local notation "IF" => modelWithCornersEuclideanHalfSpace 4
local notation "E4" => EuclideanSpace ℝ (Fin 4)

section OpenChart
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold IF ∞ M] (V : TopologicalSpace.Opens M)

theorem extChartAt_open_apply (p q : V) :
    extChartAt IF p q = extChartAt IF p.val q.val := rfl

theorem extChartAt_open_source (p q : V) :
    q ∈ (extChartAt IF p).source ↔ q.val ∈ (extChartAt IF p.val).source := by
  rw [extChartAt_source, extChartAt_source]
  change q ∈ (Set.univ : Set V) ∧ q.val ∈ (chartAt (EuclideanHalfSpace 4) p.val).source ↔ _
  simp

def openInclusion : TopCat.of V ⟶ TopCat.of M :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

/-- Intrinsic smooth simplices have precisely the ambient SC20 witness. -/
theorem into_open_smooth (k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of V)) _⦋k⦌)
    (hs : hasSmoothNeighborhood IF (op ⦋k⦌) s) :
    hasSmoothNeighborhood IF (op ⦋k⦌)
      ((TopCat.toSSet.map (openInclusion V)).app (op ⦋k⦌) s) := by
  intro z
  obtain ⟨p,U,hU,hz,hsrc,G,hG,hread⟩ := hs z
  refine ⟨p.val,U,hU,hz,?_,G,hG,?_⟩
  · intro w hw
    exact (extChartAt_open_source V p _).mp (hsrc w hw)
  · intro w hw
    exact hread w hw

/-- An ambient SC20 witness whose values lie in V is intrinsic to the
original open manifold.  The proof changes the chart center to s(z), using
the already proved half-space chart extension, and keeps every simplex value. -/
theorem of_open_smooth (k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of V)) _⦋k⦌)
    (hs : hasSmoothNeighborhood IF (op ⦋k⦌)
      ((TopCat.toSSet.map (openInclusion V)).app (op ⦋k⦌) s)) :
    hasSmoothNeighborhood IF (op ⦋k⦌) s := by
  intro z
  obtain ⟨p,U,hU,hz,hsrc,G,hG,hread⟩ := hs z
  let σ := TopCat.toSSetObjEquiv (TopCat.of V) (op ⦋k⦌) s
  have hread' : ∀ (w : Convexity.StdSimplex ℝ (Fin (k+1))),
      ∀ hw : (fun i => w.weights i) ∈ U,
      G (fun i => w.weights i) = extChartAt IF p (σ w).val := by
    intro w hw
    exact hread w hw
  let q : V := σ z
  have hp : q.val ∈ (extChartAt IF p).source := hsrc z hz
  have hq : q.val ∈ (extChartAt IF q.val).source := by
    rw [extChartAt_source]
    exact mem_chart_source (EuclideanHalfSpace 4) q.val
  obtain ⟨A,T,hA,ha,hT,hchange⟩ := GC01.halfspace_chartChange_ambient_extension p q.val q.val hp hq
  let zc : Fin (k+1) → ℝ := fun i => z.weights i
  have hGa : G zc ∈ A := by
    rw [hread' z hz]
    exact ha
  let N : Set (Fin (k+1) → ℝ) := U ∩ G ⁻¹' A
  have hN : N ∈ 𝓝 zc :=
    Filter.inter_mem (hU.mem_nhds hz) ((hG zc hz).continuousAt (hA.mem_nhds hGa))
  let W := interior N
  have hzW : zc ∈ W := mem_interior_iff_mem_nhds.mpr hN
  refine ⟨q,W,isOpen_interior,hzW,?_,T ∘ G,?_,?_⟩
  · intro w hw
    have hwN := interior_subset hw
    apply (extChartAt_open_source V q (σ w)).mpr
    apply (hchange (σ w).val (hsrc w hwN.1) ?_).1
    rw [← hread' w hwN.1]
    exact hwN.2
  · intro a haW
    have haN := interior_subset haW
    exact hT.contMDiff.contMDiffAt.comp a (hG a haN.1)
  · intro w hw
    have hwN := interior_subset hw
    change T (G (fun i => w.weights i)) = extChartAt IF q (σ w)
    rw [extChartAt_open_apply]
    have hc := hchange (σ w).val (hsrc w hwN.1)
      (show extChartAt IF p (σ w).val ∈ A by
        rw [← hread' w hwN.1]
        exact hwN.2)
    rw [hread' w hwN.1]
    exact hc.2

theorem open_smooth_iff (k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of V)) _⦋k⦌) :
    hasSmoothNeighborhood IF (op ⦋k⦌)
      ((TopCat.toSSet.map (openInclusion V)).app (op ⦋k⦌) s) ↔
      hasSmoothNeighborhood IF (op ⦋k⦌) s :=
  ⟨of_open_smooth V k s,into_open_smooth V k s⟩
end OpenChart

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

/-- Equality of the original preimage admissible species and its intrinsic
open presentation. No simplex, coefficient, face or quotient is replaced. -/
theorem original_localSmooth_eq (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) (V : TopologicalSpace.Opens (SC01.Filled x d n)) :
    letI := capFilledChartedSpace x d n hn
    P013Actual.localSmooth x d n hn ⟨Subtype.val,continuous_subtype_val⟩ =
      smoothSingularSubcomplex (Y := V) IF := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  ext a s
  change hasSmoothNeighborhood IF a
    ((TopCat.toSSet.map (openInclusion V)).app a s) ↔ hasSmoothNeighborhood IF a s
  simpa using open_smooth_iff V a.unop.len s

#print axioms of_open_smooth
#print axioms original_localSmooth_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023OpenSmooth
