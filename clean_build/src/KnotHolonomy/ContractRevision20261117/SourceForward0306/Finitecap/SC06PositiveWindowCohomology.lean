import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06VariableSlicePrism
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07CohomologyFunctor
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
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
local notation "Jb" => 𝓘(ℝ,E)
local notation "Jw" => (Jb).prod 𝓘(ℝ,ℝ)
local notation "Win" => Y × positiveWindow r
local notation "Vb" => (fun k : ℕ => (NativeSmooth (M:=Y) (Jb) k : Type _))
local notation "Vw" => (fun k : ℕ => (NativeSmooth (M:=Win) (Jw) k : Type _))
local instance wcohomBGrp : ∀ k, AddCommGroup (Vb k) := fun k => (NativeSmooth (M:=Y) (Jb) k).addCommGroup
local instance wcohomBMod : ∀ k, Module ℂ (Vb k) := fun k => (NativeSmooth (M:=Y) (Jb) k).module
local instance wcohomWGrp : ∀ k, AddCommGroup (Vw k) := fun k => (NativeSmooth (M:=Win) (Jw) k).addCommGroup
local instance wcohomWMod : ∀ k, Module ℂ (Vw k) := fun k => (NativeSmooth (M:=Win) (Jw) k).module
local notation "dB" => nativeD (M:=Y) (Jb)
local notation "dW" => nativeD (M:=Win) (Jw)
local notation "zB" => nativeD_sq (M:=Y) (Jb)
local notation "zW" => nativeD_sq (M:=Win) (Jw)
local notation "ss" => (windowSlice_smooth (Y:=Y) (E:=E) s)
local notation "sp" => (windowProjection_smooth (Y:=Y) (E:=E) (r:=r))
local notation "Sp" => nativeSmoothPullback (Jw) (Jb) (ss)
local notation "Pp" => nativeSmoothPullback (Jb) (Jw) (sp)
local notation "hS" => nativeD_pullback (Jw) (Jb) (ss)
local notation "hP" => nativeD_pullback (Jb) (Jw) (sp)
theorem windowSection_eq_id (k : ℕ) : (Sp k).comp (Pp k) = LinearMap.id := by
  rw [nativePullback_comp (Jb) (Jw) (Jb) (sp) (ss)]
  exact (nativePullback_pointwise_congr (Jb) _ (contMDiff_id : ContMDiff (Jb) (Jb) ∞ (id : Y → Y))
    (fun _ => rfl) k).trans (nativePullback_id _ k)
def windowHomotopyK : EndpointCochainHomotopy (V:=Vw) (W:=Vw) dW dW
    (fun k => (Pp k).comp (Sp k)) (fun _ => LinearMap.id) := by
  let H := variableSlicePrism (Y:=Y) (E:=E) s
  refine ⟨H.lower,?_,?_⟩
  · rw [nativePullback_comp (Jw) (Jb) (Jw) (ss) (sp), ← nativePullback_id (M:=Win) (Jw) 0]; exact H.degreeZero
  · intro k
    rw [nativePullback_comp (Jw) (Jb) (Jw) (ss) (sp), ← nativePullback_id (M:=Win) (Jw) (k+1)]; exact H.degreeSucc k
def windowSliceH (k : ℕ) := inducedCohomologyMap (V:=Vw) (W:=Vb) dW dB zW zB Sp hS k
def windowProjectionH (k : ℕ) := inducedCohomologyMap (V:=Vb) (W:=Vw) dB dW zB zW Pp hP k
theorem windowOntoBoundary (k : ℕ) :
    (windowSliceH (E:=E) (Y:=Y) s k).comp (windowProjectionH (E:=E) (Y:=Y) (r:=r) k) = LinearMap.id := by
  rw [windowSliceH,windowProjectionH,inducedComposition dB dW dB zB zW zB Pp Sp hP hS]
  have h : (fun k => (Sp k).comp (Pp k)) = (fun _ => LinearMap.id) := funext (windowSection_eq_id (E:=E) (Y:=Y) s)
  simpa only [h] using (inducedIdentity dB zB k)
theorem windowBackFromBoundary (k : ℕ) :
    (windowProjectionH (E:=E) (Y:=Y) (r:=r) k).comp (windowSliceH (E:=E) (Y:=Y) s k) = LinearMap.id := by
  rw [windowSliceH,windowProjectionH,inducedComposition dW dB dW zW zB zW Sp Pp hS hP]
  rw [homotopic_induced_equal dW dW zW zW _ _ (cochainComposition dW dB dW Sp Pp hS hP)
    (cochainIdentity dW) (windowHomotopyK (E:=E) (Y:=Y) s)]
  exact inducedIdentity dW zW k
#print axioms windowOntoBoundary
#print axioms windowBackFromBoundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
