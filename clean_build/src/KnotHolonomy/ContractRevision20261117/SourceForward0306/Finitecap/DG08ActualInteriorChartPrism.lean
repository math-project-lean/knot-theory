import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08RelativeCoordinatePrism
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualData

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Metric Function
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel
open GC01

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [SigmaCompactSpace M] [T2Space M]

/-- Same-interior relative smoothing in one actual cap chart. The conclusion
has a continuous cap-valued prism and names the positive inclusion from W.
The coordinate ball containment is a local input, not asserted for a whole SC30 sphere. -/
theorem actualInterior_chart_relative_prism
    (IM : ModelWithCorners ℝ E H) [IsManifold IM ∞ M]
    (x : TargetSpectralPoint) (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (W : GC01Data x d n hn) (p : CapFilledCarrier x d n)
    (f : C(M,CapFilledCarrier x d n)) (c : EuclideanSpace ℝ (Fin 4)) (r₀ r : ℝ) (hr : r₀ < r)
    {S U : Set M} (hS : IsClosed S) (hU : U ∈ nhdsSet S) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let IC := modelWithCornersEuclideanHalfSpace 4
    let e := extChartAt IC p
    (∀ a, f a ∈ e.source) →
    (∀ a, dist (e (f a)) c < r₀) →
    (ball c r ⊆ e.target) →
    (∀ z ∈ ball c r, e.symm z ∉ actualBoundary x d n hn) →
    ContMDiffOn IM IC ∞ f U →
    ∃ (g : C(M,CapFilledCarrier x d n)) (P : f.Homotopy g),
      ContMDiff IM IC ∞ g ∧ (∀ z, P z ∉ actualBoundary x d n hn) ∧
      (∀ z, W.firstCopy (P z) ∉ range (inclusion (actualBoundary x d n hn) false)) ∧
      ∀ (t : Icc (0 : ℝ) 1) (a : M), a ∈ S → P (t,a) = f a := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let IC := modelWithCornersEuclideanHalfSpace 4
  let e := extChartAt IC p
  dsimp only
  intro hsrc hdist htar hint hfU
  let q : C(M,EuclideanSpace ℝ (Fin 4)) :=
    ⟨fun a => e (f a), (continuousOn_extChartAt (I := IC) (x := p)).comp_continuous f.continuous hsrc⟩
  have hqU : ContMDiffOn IM (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) ∞ q U :=
    (contMDiffOn_extChartAt (I := IC) (x := p)).comp hfU (fun a _ => by simpa only [mem_preimage,extChartAt,OpenPartialHomeomorph.extend_source] using hsrc a)
  obtain ⟨k,P,_,hP,hfix⟩ := relative_coordinate_ball_smoothing IM q c r₀ r hr hdist hS hU hqU
  have he0 (a : M) : P ((0 : unitInterval), a) = q a := P.map_zero_left a
  have he1 (a : M) : P ((1 : unitInterval), a) = k a := P.map_one_left a
  have hk (a : M) : k a ∈ e.target := by
    have h := hP ((1 : unitInterval),a)
    rw [he1 a] at h
    exact htar h
  let g : C(M,CapFilledCarrier x d n) := ⟨fun a => e.symm (k a),
    (continuousOn_extChartAt_symm (I := IC) p).comp_continuous k.contMDiff.continuous hk⟩
  let Q : f.Homotopy g :=
    { toFun := fun z => e.symm (P z)
      continuous_toFun := (continuousOn_extChartAt_symm (I := IC) p).comp_continuous
        P.continuous (fun z => htar (hP z))
      map_zero_left := by
        intro a
        rw [he0 a]
        exact e.left_inv (hsrc a)
      map_one_left := by
        intro a
        rw [he1 a]
        rfl }
  refine ⟨g,Q,?_,fun z => hint (P z) (hP z),?_,?_⟩
  · exact contMDiffOn_univ.mp ((contMDiffOn_extChartAt_symm (I := IC) p).comp
      k.contMDiff.contMDiffOn (fun a _ => hk a))
  · intro z hz
    apply hint (P z) (hP z)
    rcases hz with ⟨a,ha⟩
    have hb := (inclusion_eq_iff (actualBoundary x d n hn) false true a (Q z)).mp ha
    rcases hb.2 with hbad | hB
    · contradiction
    · change Q z ∈ actualBoundary x d n hn
      rwa [← hb.1]
  · intro t a ha
    change e.symm (P (t,a)) = f a
    rw [hfix t a ha]
    exact e.left_inv (hsrc a)
#print axioms actualInterior_chart_relative_prism
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
