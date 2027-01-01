import Retained809NormalDet
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GG13 GG13CoverNative GG17

theorem retained949_normal_local_diffeo (n:ℕ) (hn:0<n) (z:Model 4)
 (hz:normalProjection z≠0) :
 ∃P:PartialDiffeomorph 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4) (Model 4) (Model 4) ∞,
 z∈P.source ∧ (∀y∈P.source,P y=normalUniformizingCoordinates n y) ∧
 P.source⊆{y|normalProjection y≠0} := by
 let N:=normalUniformizingCoordinates n
 have cs (y:Model 4) (hy:normalProjection y≠0):ContDiffAt ℝ ∞ N y :=
  normalUniformizingCoordinates_contDiffAt n hy
 have det (y:Model 4) (hy:normalProjection y≠0):(fderiv ℝ N y).toLinearMap.det≠0 := by
  have ht:(originalSplitE4.symm y).2≠0:=hy
  have h:=source910_original_normal_det n (originalSplitE4.symm y) ht
  have h':(fderiv ℝ N y).det=(n:ℝ):=by simpa only [originalSplitE4.apply_symm_apply] using h
  change (fderiv ℝ N y).det≠0
  rw [h']
  exact_mod_cast hn.ne'
 let E (y:Model 4) (hy:normalProjection y≠0):Model 4≃L[ℝ]Model 4:=
  ((fderiv ℝ N y).toLinearMap.equivOfDetNeZero (det y hy)).toContinuousLinearEquiv
 have fd (y:Model 4) (hy:normalProjection y≠0):HasFDerivAt N (E y hy).toContinuousLinearMap y :=
  ((cs y hy).differentiableAt (by simp)).hasFDerivAt
 have strict:HasStrictFDerivAt N (E z hz).toContinuousLinearMap z :=
  (cs z hz).hasStrictFDerivAt (by simp)
 let H:=strict.toOpenPartialHomeomorph N
 have ef:(H:Model 4→Model 4)=N:=strict.toOpenPartialHomeomorph_coe
 have os:IsOpen {y:Model 4|normalProjection y≠0}:=isOpen_ne.preimage normalProjection.continuous
 let P:OpenPartialHomeomorph (Model 4) (Model 4):=(OpenPartialHomeomorph.ofSet _ os).trans H
 have fw:ContDiffOn ℝ ∞ P P.source := by
  intro y hy
  change ContDiffWithinAt ℝ ∞ H P.source y
  rw [ef]
  exact (cs y hy.1).contDiffWithinAt
 have bw:ContDiffOn ℝ ∞ P.symm P.target := by
  intro y hy
  change ContDiffWithinAt ℝ ∞ H.symm P.target y
  have cf:ContDiffAt ℝ ∞ H (H.symm y):=by rw [ef];exact cs _ hy.2
  have df:HasFDerivAt H (E _ hy.2).toContinuousLinearMap (H.symm y):=by rw [ef];exact fd _ hy.2
  exact (H.contDiffAt_symm (f₀':=E _ hy.2) hy.1 df cf).contDiffWithinAt
 let Q:PartialDiffeomorph 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4) (Model 4) (Model 4) ∞ :=
  { P with contMDiffOn_toFun:=contMDiffOn_iff_contDiffOn.mpr fw
           contMDiffOn_invFun:=contMDiffOn_iff_contDiffOn.mpr bw }
 refine ⟨Q,⟨hz,strict.mem_toOpenPartialHomeomorph_source⟩,?_,fun _ h=>h.1⟩
 intro y _
 exact congrFun ef y
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
