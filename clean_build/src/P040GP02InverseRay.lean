import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02OriginalOrientationOnX
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology
open scoped Manifold ContDiff Topology
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXOrientation
open Geometry.GP02
local notation "V" => Model 4
local notation "I4" => 𝓡 4
local notation "TopForm" => V [⋀^Fin 4]→L[ℝ] ℝ

section
variable {N X M : Type*} [TopologicalSpace N] [TopologicalSpace X] [TopologicalSpace M]
    [ChartedSpace V N] [ChartedSpace V X] [ChartedSpace V M]
    {f : N → X} (hf : IsOpenEmbedding f)
    (D : Diffeomorph I4 I4 N (pieceImage hf) ∞)
    (a₀ : N) (j : N → M)

def inverseExtended (q : X) : M := by
  classical
  exact dite (q ∈ pieceImage hf) (fun h => j (D.symm ⟨q,h⟩)) (fun _ => j a₀)

theorem inverseExtended_on (q : pieceImage hf) :
    inverseExtended hf D a₀ j q.val = j (D.symm q) := by
  simp only [inverseExtended,dif_pos q.property]

theorem inverseExtended_smooth (hj : ContMDiff I4 I4 ∞ j) :
    ContMDiffOn I4 I4 ∞ (inverseExtended hf D a₀ j) (pieceImage hf) := by
  intro q hq
  let q' : pieceImage hf := ⟨q,hq⟩
  have h := (hj.comp D.symm.contMDiff) q'
  have he : (fun p : pieceImage hf => inverseExtended hf D a₀ j p.val) = j ∘ D.symm :=
    funext (inverseExtended_on hf D a₀ j)
  rw [←he] at h
  exact (contMDiffAt_subtype_iff.mp h).contMDiffWithinAt

variable (hD : ∀ p, (D p).val = f p)
include hD

theorem inverseExtended_comp (p : N) : inverseExtended hf D a₀ j (f p) = j p := by
  rw [←hD p,inverseExtended_on,Diffeomorph.symm_apply_apply]

theorem inverseExtended_mapFrame (hj : ContMDiff I4 I4 ∞ j)
    (hJ : ∀ p, mfderiv I4 I4 j p = ContinuousLinearMap.id ℝ V)
    (p : N) (v : V) :
    mfderiv I4 I4 (inverseExtended hf D a₀ j) (f p) (mfderiv I4 I4 f p v) = v := by
  let H := inverseExtended hf D a₀ j
  have hcomp : H ∘ f = j := funext (inverseExtended_comp hf D a₀ j hD)
  have hfp : f p ∈ pieceImage hf := mem_range_self p
  have hHs := (inverseExtended_smooth hf D a₀ j hj).contMDiffAt ((pieceImage hf).isOpen.mem_nhds hfp)
  have hfEq : f = (Subtype.val : pieceImage hf → X) ∘ D := funext (fun q => (hD q).symm)
  have hfS : ContMDiff I4 I4 ∞ f := by
    rw [hfEq]
    exact contMDiff_subtype_val.comp D.contMDiff
  have e := mfderiv_comp p (hHs.mdifferentiableAt (by simp)) ((hfS p).mdifferentiableAt (by simp))
  rw [hcomp,hJ p] at e
  exact congrArg (fun L : V →L[ℝ] V => L v) e.symm

theorem inverseExtended_positive_iff (hj : ContMDiff I4 I4 ∞ j)
    (hJ : ∀ p, mfderiv I4 I4 j p = ContinuousLinearMap.id ℝ V)
    (O : SmoothOrientation (n := 4) M) (p : N) (w : Fin 4 → V) :
    (0 < O.topForm (inverseExtended hf D a₀ j (f p))
      (fun i => mfderiv I4 I4 (inverseExtended hf D a₀ j) (f p) (w i))) ↔
    transportedPositive (mfderiv I4 I4 f p) (O.topForm (j p)) w := by
  let L : V →L[ℝ] V := mfderiv I4 I4 (inverseExtended hf D a₀ j) (f p)
  let J : V →L[ℝ] V := mfderiv I4 I4 f p
  let A : TopForm := O.topForm (j p)
  have hpoint : (O.topForm (inverseExtended hf D a₀ j (f p)) : TopForm) = A := by
    unfold A
    rw [inverseExtended_comp hf D a₀ j hD]
  change 0 < (O.topForm (inverseExtended hf D a₀ j (f p)) : TopForm) (fun i => L (w i)) ↔
    transportedPositive J A w
  rw [hpoint]
  have ht (v : V) : L (J v) = v := inverseExtended_mapFrame hf D a₀ j hD hj hJ p v
  constructor
  · intro h
    have hb : Surjective J := (openPiece_mfderiv_bijective hf D hD p).2
    choose v hv using fun i : Fin 4 => hb (w i)
    have he : (fun i => L (w i)) = v := funext (fun i => (congrArg L (hv i).symm).trans (ht (v i)))
    exact ⟨v,hv,he ▸ h⟩
  · rintro ⟨v,hv,h⟩
    have he : (fun i => L (w i)) = v := funext (fun i => (congrArg L (hv i).symm).trans (ht (v i)))
    rw [he]
    exact h

end
#print axioms inverseExtended_positive_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXOrientation
