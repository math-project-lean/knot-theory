import GP031061CompactSurfaceRayRealization
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology
open scoped Manifold ContDiff Topology
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031061.SurfaceOrient
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
local notation "V" => Model 2
local notation "I4" => 𝓡 2
local notation "TopForm" => V [⋀^Fin 2]→L[ℝ] ℝ

open KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
variable {X N M H : Type*} [TopologicalSpace X] [ChartedSpace V X]
    [TopologicalSpace H] (J : ModelWithCorners ℝ V H) [TopologicalSpace N] [ChartedSpace H N]
    [TopologicalSpace M] [ChartedSpace V M]
    {f : N→X} (hf : IsOpenEmbedding f) (D : Diffeomorph J I4 N (pieceImage hf) ∞)
    (hD : ∀p,(D p).val=f p) (p₀ : N) (U : TopologicalSpace.Opens N) (g : N→M)
    (gs : ContMDiffOn J I4 ∞ g U)
local notation "Y" => pieceImage hf
def pulledPatchDomain : TopologicalSpace.Opens X := ⟨f '' U,hf.isOpenMap _ U.isOpen⟩
def inverseParameter (q : X) : M := by
  classical
  exact dite (q∈Y) (fun h=>g (D.symm ⟨q,h⟩)) (fun _=>g p₀)
omit [TopologicalSpace M] [ChartedSpace V M] in
private theorem inverseParameter_eq (q : Y) : inverseParameter J hf D p₀ g q.val=g (D.symm q) := by
  simp [inverseParameter,q.property]
include hD in
omit [TopologicalSpace M] [ChartedSpace V M] in
theorem inverseParameter_after (p : N) : inverseParameter J hf D p₀ g (f p)=g p := by
  rw [←hD p,inverseParameter_eq,Diffeomorph.symm_apply_apply]
include hD gs in
theorem inverseParameter_smoothOn :
    ContMDiffOn I4 I4 ∞ (inverseParameter J hf D p₀ g) (pulledPatchDomain hf U) := by
  rintro _ ⟨p,hp,rfl⟩
  have hs : ContMDiffAt J I4 ∞ g (D.symm (D p)) := by rw [Diffeomorph.symm_apply_apply]; exact gs.contMDiffAt (U.isOpen.mem_nhds hp)
  have h := hs.comp (D p) (D.symm.contMDiff (D p))
  have hh : (fun q : Y => inverseParameter J hf D p₀ g q.val)=g ∘ D.symm :=
    funext (inverseParameter_eq J hf D p₀ g)
  rw [←hh] at h
  rw [←hD p]
  exact (contMDiffAt_subtype_iff.mp h).contMDiffWithinAt

include hD gs in
theorem inverseParameter_chain (p : N) (hp : p∈U) (v : V) :
    mfderiv I4 I4 (inverseParameter J hf D p₀ g) (f p) (mfderiv J I4 f p v)=mfderiv J I4 g p v := by
  let F := inverseParameter J hf D p₀ g
  let W := pulledPatchDomain hf U
  have mem : f p∈W := ⟨p,hp,rfl⟩
  have sf : ContMDiff J I4 ∞ f := by
    have eq : f = Subtype.val ∘ D := funext (fun z=>(hD z).symm)
    rw [eq]; exact contMDiff_subtype_val.comp D.contMDiff
  have hF : ContMDiffAt I4 I4 ∞ F (f p) :=
    (inverseParameter_smoothOn J hf D hD p₀ U g gs).contMDiffAt (W.isOpen.mem_nhds mem)
  have eq : F ∘ f=g := funext (inverseParameter_after J hf D hD p₀ g)
  have diff := mfderiv_comp p (hF.mdifferentiableAt (by simp)) ((sf p).mdifferentiableAt (by simp))
  rw [eq] at diff
  exact congrArg (fun L : V→L[ℝ]V=>L v) diff.symm
#print axioms inverseParameter_chain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031061.SurfaceOrient
