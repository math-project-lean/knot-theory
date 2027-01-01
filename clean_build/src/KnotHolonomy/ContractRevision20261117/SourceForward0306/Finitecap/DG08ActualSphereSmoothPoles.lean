import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08OriginalCapFiniteSmoothing
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08SpherePoleFlatten
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter CategoryTheory
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open CurrentSphereGeometry GC01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

noncomputable def actualSpherePolePad (f : C(Sphere2,ActualCapInterior x d n hn)) :
    f.Homotopy (f.comp flatSphereMap) where
  toFun q := f (flattenSpherePoles q)
  continuous_toFun := f.continuous.comp flattenSpherePoles.continuous
  map_zero_left := fun p => congrArg f (flattenSpherePoles.map_zero_left p)
  map_one_left := fun _ => rfl

/-- Smooth the supplied literal sphere relative to both of its original
pole values. A preliminary homotopy fixing both poles makes the map
locally constant there. Every chart replacement then fixes those two
points even when the original map was nonsmooth nearby. -/
theorem actualSphere_finite_smooth_fix_poles (f : C(Sphere2,ActualCapInterior x d n hn)) :
    letI := capFilledChartedSpace x d n hn
    let IC := modelWithCornersEuclideanHalfSpace 4
    ∃ (g : C(Sphere2,ActualCapInterior x d n hn)) (Q : f.Homotopy g),
      ContMDiff (𝓡 2) IC ∞ (fun p => (g p).val) ∧
      IsCompact (range Q) ∧
      ∀ t : I, Q (t,Sphere2.north)=f Sphere2.north ∧ Q (t,Sphere2.south)=f Sphere2.south := by
  letI := capFilledChartedSpace x d n hn
  let IC := modelWithCornersEuclideanHalfSpace 4
  dsimp only
  let f' := f.comp flatSphereMap
  let S : Set Sphere2 := {Sphere2.north,Sphere2.south}
  have hS : IsClosed S := (Set.toFinite S).isClosed
  obtain ⟨N,P,hN,hP,hnN,hsP,heN,heP⟩ := flatSphereMap_locally_constant_poles
  have hNP : S ⊆ N∪P := by
    intro p hp
    rcases (show p = Sphere2.north ∨ p = Sphere2.south by simpa [S] using hp) with h | h
    · exact Or.inl (h ▸ hnN)
    · exact Or.inr (h ▸ hsP)
  have hNsm : ContMDiffOn (𝓡 2) IC ∞ (fun p => (f' p).val) N :=
    (contMDiffOn_const (c := (f Sphere2.north).val)).congr
      (fun p hp => congrArg (fun q => (f q).val) (heN hp))
  have hPsm : ContMDiffOn (𝓡 2) IC ∞ (fun p => (f' p).val) P :=
    (contMDiffOn_const (c := (f Sphere2.south).val)).congr
      (fun p hp => congrArg (fun q => (f q).val) (heP hp))
  have hsm : ContMDiffOn (𝓡 2) IC ∞ (fun p => (f' p).val) (N∪P) := by
    intro p hp
    rcases hp with hp | hp
    · exact (hNsm.contMDiffAt (hN.mem_nhds hp)).contMDiffWithinAt
    · exact (hPsm.contMDiffAt (hP.mem_nhds hp)).contMDiffWithinAt
  obtain ⟨g,H,hg,_,hH⟩ := actualCap_finite_chart_smoothing (𝓡 2) x d n hn f' hS
    (hN.union hP) hNP hsm
  let L := actualSpherePolePad x d n hn f
  let Q := L.trans H
  have hfix (s : I) {p : Sphere2} (hp : p∈S) : L (s,p)=f p := by
    change f (flattenSpherePoles (s,p))=f p
    rcases (show p = Sphere2.north ∨ p = Sphere2.south by simpa [S] using hp) with rfl | rfl
    · rw [flattenSpherePoles_north]
    · rw [flattenSpherePoles_south]
  refine ⟨g,Q,hg,isCompact_range Q.continuous,?_⟩
  have hfix' (s : I) {p : Sphere2} (hp : p∈S) : Q (s,p)=f p := by
    change L.trans H (s,p)=f p
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hfix _ hp
    · exact (hH _ _ hp).trans ((L.map_one_left p).symm.trans (hfix 1 hp))
  intro t
  exact ⟨hfix' t (by simp [S]),hfix' t (by simp [S])⟩

#print axioms actualSphere_finite_smooth_fix_poles
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
