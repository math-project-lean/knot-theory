import GP031061PatchInverseReadbackV3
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
variable {X N M H : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold I4 ∞ X]
    [TopologicalSpace H] (J : ModelWithCorners ℝ V H) [TopologicalSpace N] [ChartedSpace H N]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold I4 ∞ M] [T2Space M]
    {f : N→X} (hf : IsOpenEmbedding f) (D : Diffeomorph J I4 N (pieceImage hf) ∞)
    (hD : ∀p,(D p).val=f p) (p₀ : N) (U : TopologicalSpace.Opens N) (g : N→M)
    (gs : ContMDiffOn J I4 ∞ g U)
local notation "Y" => pieceImage hf
include hD gs in
theorem patchFromActualBranch (hp₀ : p₀∈U) (O : SmoothOrientation (n:=2) M) {R : X→(Fin 2→V)→Prop}
    (sur : ∀p∈U,Surjective (mfderiv J I4 f p))
    (ray : ∀p∈U,∀w,R (f p) w ↔ ∃v : Fin 2→V,
      (∀i,mfderiv J I4 f p (v i)=w i) ∧ 0<O.topForm (g p) (fun i=>mfderiv J I4 g p (v i))) :
    ∃ C : RealizedPatch X R,f p₀∈C.U := by
  let F := inverseParameter J hf D p₀ g
  let W := pulledPatchDomain hf U
  have agree : ∀q∈W,∀w,0<localOrientationForm O F q w ↔ R q w := by
    rintro _ ⟨p,hp,rfl⟩ w
    rw [ray p hp]
    change 0 < O.topForm (F (f p)) (fun i=>mfderiv I4 I4 F (f p) (w i)) ↔ _
    have ep : F (f p)=g p := inverseParameter_after J hf D hD p₀ g p
    rw [ep]
    constructor
    · intro h
      choose v hv using fun i=>sur p hp (w i)
      refine ⟨v,hv,?_⟩
      have ev : (fun i=>mfderiv I4 I4 F (f p) (w i))=(fun i=>mfderiv J I4 g p (v i)) := by
        funext i; rw [←hv i]; exact inverseParameter_chain J hf D hD p₀ U g gs p hp _
      exact lt_of_lt_of_eq h (congrArg (fun z : Fin 2→V=>O.topForm (g p) z) ev)
    · rintro ⟨v,hv,h⟩
      have ev : (fun i=>mfderiv I4 I4 F (f p) (w i))=(fun i=>mfderiv J I4 g p (v i)) := by
        funext i; rw [←hv i]; exact inverseParameter_chain J hf D hD p₀ U g gs p hp _
      exact lt_of_lt_of_eq h (congrArg (fun z : Fin 2→V=>O.topForm (g p) z) ev.symm)
  exact ⟨realizedByMap W O F (inverseParameter_smoothOn J hf D hD p₀ U g gs) agree,⟨p₀,hp₀,rfl⟩⟩
#print axioms patchFromActualBranch
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031061.SurfaceOrient
