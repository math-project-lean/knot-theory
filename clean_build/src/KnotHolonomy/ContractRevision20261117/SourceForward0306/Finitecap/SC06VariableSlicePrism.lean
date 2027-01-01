import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06PositiveWindowModels
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07SmoothHomotopyOperator
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
open SC01 SC07
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
variable {r : ℝ} (s : positiveWindow r)
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JY" => 𝓘(ℝ,E)
local notation "JW" => (JY).prod JR
local notation "Win" => Y × positiveWindow r

theorem window_range : range (JW) = (univ : Set (E × ℝ)) := by
  ext p; exact ⟨fun _ => trivial,fun _ => ⟨p,rfl⟩⟩
theorem window_convex : Convex ℝ (range (JW)) := by
  rw [window_range]; exact convex_univ
theorem window_closed : IsClosed (range (JW)) := by rw [window_range]; exact isClosed_univ
def windowProjection : Win → Y := Prod.fst
def windowSlice (b : Y) : Win := (b,s)
theorem windowSlice_smooth : ContMDiff JY JW ∞ (windowSlice (Y:=Y) s) :=
  contMDiff_id.prodMk contMDiff_const
theorem windowProjection_smooth : ContMDiff JW JY ∞ (windowProjection (Y:=Y) (r:=r)) := contMDiff_fst
theorem windowEndpoint_smooth :
    ContMDiff JW JW ∞ (windowSlice (Y:=Y) s ∘ windowProjection (Y:=Y) (r:=r)) :=
  (windowSlice_smooth s).comp windowProjection_smooth
local notation "VW" => (fun k : ℕ => (NativeSmooth (M:=Win) (JW) k : Type _))
local instance windowGroup : ∀ k, AddCommGroup (VW k) := fun k => (NativeSmooth (M:=Win) (JW) k).addCommGroup
local instance windowModule : ∀ k, Module ℂ (VW k) := fun k => (NativeSmooth (M:=Win) (JW) k).module
def variableSlicePrism :
    EndpointCochainHomotopy (V:=VW) (W:=VW) (nativeD (JW)) (nativeD (JW))
      (nativeSmoothPullback (JW) (JW) (windowEndpoint_smooth (Y:=Y) s))
      (nativeSmoothPullback (JW) (JW) (contMDiff_id : ContMDiff (JW) (JW) ∞ (id : Win → Win))) :=
  smoothHomotopyOperator (JW) window_convex window_closed (slideWindow_smooth (JY) s)
    contMDiff_id (windowEndpoint_smooth s) (slideWindow_zero s) (slideWindow_one s)
#print axioms window_range
#print axioms variableSlicePrism
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
