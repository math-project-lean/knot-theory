import KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientLocalRegularity
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.VectorBundle.Basic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter Bundle Manifold Module Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
namespace KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientTrivialization
attribute [local instance] Classical.propDecidable

run_cmd do let e ← IO.getStderr; e.putStrLn "B134:BEGIN:NOT_PASS"; e.flush

def localQuotientCoordinate :
  ∀ {K : Representative} (d : ImmersedDisk K) (a p : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  CompletionNormalQuotientTransport.CompletedNormalFiber d p →L[ℝ] (Model 2) :=
  fun {K} d a p =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  if hp : p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a then
    (CompletionNormalQuotientLocalFactory.localFiberEquiv d a p hp).toContinuousLinearMap
  else 0

def localCoordinateTotal :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  CompletionNormalQuotientTopology.NormalTotal d → Completion.Surface d × Model 2 :=
  fun {K} d a =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  fun w => (w.proj, localQuotientCoordinate d a w.proj w.snd)

theorem localCoordinateTotal_quotient :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (v : CompletionNormalQuotientTopology.AmbientTotal d) (hv : v.proj ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a),
    localCoordinateTotal d a (CompletionNormalQuotientTopology.normalQuotientMap d v) =
      CompletionNormalQuotientLocalFactory.localProjectionTotal d a v := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro v hv
  apply Prod.ext
  · rfl
  · change localQuotientCoordinate d a v.proj
      ((CompletionNormalQuotientTransport.completedTangentImage d v.proj).mkQ v.snd) = _
    unfold localQuotientCoordinate
    rw [dite_eq_left hv]
    exact CompletionNormalQuotientLocalFactory.localFiberEquiv_mkQ d a v.proj hv v.snd

theorem localCoordinateTotal_continuousOn :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ContinuousOn (localCoordinateTotal d a)
    ((Bundle.TotalSpace.proj : CompletionNormalQuotientTopology.NormalTotal d → Completion.Surface d) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  apply ((CompletionNormalQuotientTopology.normalQuotientMap_isQuotientMap d).continuousOn_isOpen_iff
    ((CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).preimage
      (CompletionNormalQuotientTopology.normalTotal_proj_continuous d))).mpr
  exact (CompletionNormalQuotientLocalRegularity.localProjectionTotal_continuousOn d a).congr
    (fun v hv => localCoordinateTotal_quotient d a v hv)

run_cmd do let e ← IO.getStderr; e.putStrLn "B134:COORDINATE:NOT_PASS"; e.flush

theorem localCoordinateTotal_left_inv :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (w : CompletionNormalQuotientTopology.NormalTotal d) (hw : w ∈ ((Bundle.TotalSpace.proj : CompletionNormalQuotientTopology.NormalTotal d → Completion.Surface d) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a)),
    (CompletionNormalQuotientTopology.normalQuotientMap d ∘ CompletionNormalQuotientLocalFactory.localLiftTotal d a) (localCoordinateTotal d a w) = w := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro w hw
  rcases w with ⟨p, q⟩
  have hp : p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a := hw
  change CompletionNormalQuotientTopology.normalQuotientMap d
    (CompletionNormalQuotientLocalFactory.localLiftTotal d a (p, localQuotientCoordinate d a p q)) =
      (⟨p, q⟩ : CompletionNormalQuotientTopology.NormalTotal d)
  rw [CompletionNormalQuotientLocalFactory.localLiftTotal_quotient d a p hp]
  apply congrArg (Bundle.TotalSpace.mk p)
  unfold localQuotientCoordinate
  rw [dite_eq_left hp]
  exact (CompletionNormalQuotientLocalFactory.localFiberEquiv d a p hp).symm_apply_apply q

theorem localCoordinateTotal_right_inv :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (x : Completion.Surface d × Model 2) (hx : x ∈ (CompletionNormalQuotientLocalFactory.localBaseSet d a ×ˢ (Set.univ : Set (Model 2)))),
    localCoordinateTotal d a ((CompletionNormalQuotientTopology.normalQuotientMap d ∘ CompletionNormalQuotientLocalFactory.localLiftTotal d a) x) = x := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro x hx
  rcases x with ⟨p, z⟩
  have hp : p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a := hx.1
  change localCoordinateTotal d a
    (CompletionNormalQuotientTopology.normalQuotientMap d
      (CompletionNormalQuotientLocalFactory.localLiftTotal d a (p, z))) = (p, z)
  rw [CompletionNormalQuotientLocalFactory.localLiftTotal_quotient d a p hp]
  apply Prod.ext
  · rfl
  · change localQuotientCoordinate d a p
      ((CompletionNormalQuotientLocalFactory.localFiberEquiv d a p hp).symm z) = z
    unfold localQuotientCoordinate
    rw [dite_eq_left hp]
    exact (CompletionNormalQuotientLocalFactory.localFiberEquiv d a p hp).apply_symm_apply z

theorem localInverseTotal_continuousOn :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ContinuousOn (CompletionNormalQuotientTopology.normalQuotientMap d ∘ CompletionNormalQuotientLocalFactory.localLiftTotal d a)
    (CompletionNormalQuotientLocalFactory.localBaseSet d a ×ˢ (Set.univ : Set (Model 2))) := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  exact (CompletionNormalQuotientTopology.normalQuotientMap_continuous d).comp_continuousOn
    (CompletionNormalQuotientLocalRegularity.localLiftTotal_continuousOn d a)

run_cmd do let e ← IO.getStderr; e.putStrLn "B134:INVERSES:NOT_PASS"; e.flush

def quotientTrivialization :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  Bundle.Trivialization (Model 2)
    (Bundle.TotalSpace.proj : CompletionNormalQuotientTopology.NormalTotal d → Completion.Surface d) :=
  fun {K} d a =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ({
    toFun := localCoordinateTotal d a
    invFun := CompletionNormalQuotientTopology.normalQuotientMap d ∘ CompletionNormalQuotientLocalFactory.localLiftTotal d a
    source := ((Bundle.TotalSpace.proj : CompletionNormalQuotientTopology.NormalTotal d → Completion.Surface d) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a)
    target := (CompletionNormalQuotientLocalFactory.localBaseSet d a ×ˢ (Set.univ : Set (Model 2)))
    map_source' := fun w hw => ⟨hw, Set.mem_univ _⟩
    map_target' := fun x hx => hx.1
    left_inv' := localCoordinateTotal_left_inv d a
    right_inv' := localCoordinateTotal_right_inv d a
    open_source := (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).preimage
      (CompletionNormalQuotientTopology.normalTotal_proj_continuous d)
    open_target := (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).prod isOpen_univ
    continuousOn_toFun := localCoordinateTotal_continuousOn d a
    continuousOn_invFun := localInverseTotal_continuousOn d a
    baseSet := CompletionNormalQuotientLocalFactory.localBaseSet d a
    open_baseSet := CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun w hw => rfl
  } : Bundle.Trivialization (Model 2)
    (Bundle.TotalSpace.proj : CompletionNormalQuotientTopology.NormalTotal d → Completion.Surface d))

run_cmd do let e ← IO.getStderr; e.putStrLn "B134:RECORD:NOT_PASS"; e.flush

theorem localQuotientCoordinate_full_value :
  @localQuotientCoordinate = (fun (K : Representative) (d : ImmersedDisk K)
    (a p : Completion.Surface d) =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  if hp : p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a then
    (CompletionNormalQuotientLocalFactory.localFiberEquiv d a p hp).toContinuousLinearMap
  else 0) := by
  rfl

theorem localCoordinateTotal_full_value :
  @localCoordinateTotal = (fun (K : Representative) (d : ImmersedDisk K)
    (a : Completion.Surface d) =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  fun w => (w.proj, localQuotientCoordinate d a w.proj w.snd)) := by
  rfl

theorem quotientTrivialization_full_value :
  @quotientTrivialization = (fun (K : Representative) (d : ImmersedDisk K)
    (a : Completion.Surface d) =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ({
    toFun := localCoordinateTotal d a
    invFun := CompletionNormalQuotientTopology.normalQuotientMap d ∘ CompletionNormalQuotientLocalFactory.localLiftTotal d a
    source := ((Bundle.TotalSpace.proj : CompletionNormalQuotientTopology.NormalTotal d → Completion.Surface d) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a)
    target := (CompletionNormalQuotientLocalFactory.localBaseSet d a ×ˢ (Set.univ : Set (Model 2)))
    map_source' := fun w hw => ⟨hw, Set.mem_univ _⟩
    map_target' := fun x hx => hx.1
    left_inv' := localCoordinateTotal_left_inv d a
    right_inv' := localCoordinateTotal_right_inv d a
    open_source := (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).preimage
      (CompletionNormalQuotientTopology.normalTotal_proj_continuous d)
    open_target := (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).prod isOpen_univ
    continuousOn_toFun := localCoordinateTotal_continuousOn d a
    continuousOn_invFun := localInverseTotal_continuousOn d a
    baseSet := CompletionNormalQuotientLocalFactory.localBaseSet d a
    open_baseSet := CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun w hw => rfl
  } : Bundle.Trivialization (Model 2)
    (Bundle.TotalSpace.proj : CompletionNormalQuotientTopology.NormalTotal d → Completion.Surface d))) := by
  rfl

theorem quotientTrivialization_baseSet :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  (quotientTrivialization d a).baseSet = CompletionNormalQuotientLocalFactory.localBaseSet d a := by
  intro K d a
  rfl

theorem quotientTrivialization_fiber :
  ∀ {K : Representative} (d : ImmersedDisk K) (a p : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (hp : p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a) (q : CompletionNormalQuotientTransport.CompletedNormalFiber d p),
    quotientTrivialization d a (⟨p,q⟩ : CompletionNormalQuotientTopology.NormalTotal d) =
      (p,CompletionNormalQuotientLocalFactory.localFiberEquiv d a p hp q) := by
  intro K d a p
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro hp q
  change (p, localQuotientCoordinate d a p q) = _
  unfold localQuotientCoordinate
  rw [dite_eq_left hp]
  rfl

theorem quotientTrivialization_quotient_square :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (v : CompletionNormalQuotientTopology.AmbientTotal d) (hv : v.proj ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a),
    quotientTrivialization d a (CompletionNormalQuotientTopology.normalQuotientMap d v) =
      CompletionNormalQuotientLocalFactory.localProjectionTotal d a v := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  exact localCoordinateTotal_quotient d a

theorem quotientTrivialization_toFun :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  (quotientTrivialization d a : CompletionNormalQuotientTopology.NormalTotal d → Completion.Surface d × Model 2) =
    localCoordinateTotal d a := by
  intro K d a
  rfl

theorem quotientTrivialization_inverse_fun :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ((quotientTrivialization d a).toOpenPartialHomeomorph.symm :
      (Completion.Surface d × Model 2) → CompletionNormalQuotientTopology.NormalTotal d) =
    CompletionNormalQuotientTopology.normalQuotientMap d ∘ CompletionNormalQuotientLocalFactory.localLiftTotal d a := by
  intro K d a
  rfl

theorem quotientTrivialization_isLinear :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  (quotientTrivialization d a).IsLinear ℝ := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  constructor
  intro p hp
  exact (localQuotientCoordinate d a p).toLinearMap.isLinear

run_cmd do let e ← IO.getStderr; e.putStrLn "B134:SOURCE_EOF:NOT_PASS"; e.flush

end KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientTrivialization

-- Preserve the same decision procedure for appended whole-contract expressions.
attribute [local instance] Classical.propDecidable
