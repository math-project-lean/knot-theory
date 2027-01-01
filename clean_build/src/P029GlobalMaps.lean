import P029CohomologyBridge

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Global
open SC01 SC20Actual P022Homological
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local instance : ∀ k, AddCommGroup (OmegaF x d n hn k) := filledGroups x d n hn
local instance : ∀ k, Module ℂ (OmegaF x d n hn k) := filledMods x d n hn
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn

theorem absolute_complex_smul (q : ℕ) (c : ℂ) (a : OmegaF x d n hn q) :
    SC22.absoluteIntegration x d n hn q (c • a) =
      c • SC22.absoluteIntegration x d n hn q a := by
  apply SSet.chainComplex_hom_ext
  intro s
  have hs : (SC22.actualSmoothSingular x d n hn).ιChainComplex s ≫
      (c • SC22.absoluteIntegration x d n hn q a) =
    c • ((SC22.actualSmoothSingular x d n hn).ιChainComplex s ≫
      SC22.absoluteIntegration x d n hn q a) := by
    apply ModuleCat.hom_ext
    ext r
    rfl
  rw [hs]
  unfold SC22.absoluteIntegration
  rw [SC22.ι_cochainOfValues, SC22.ι_cochainOfValues]
  apply ModuleCat.hom_ext
  ext r
  change r.down • SC22R1.simplexIntegral x d n hn q s.val s.property (c • a) =
    c • (r.down • SC22R1.simplexIntegral x d n hn q s.val s.property a)
  rw [SC22R1.simplexIntegral_smul, smul_comm]

theorem relative_complex_smul (q : ℕ) (c : ℂ) (a : Erel x d n hn q) :
    SC22.relativeIntegration x d n hn q (c • a) =
      c • SC22.relativeIntegration x d n hn q a := by
  apply (cancel_epi (((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff).f q)).mp
  change relativeForget (filledSmoothBoundaryPair x d n hn) q
      (SC22.relativeIntegration x d n hn q (c • a)) = _
  rw [SC22.relativeIntegration_forget]
  have hs : ∀ b : RelativeCochain (filledSmoothBoundaryPair x d n hn) q,
      ((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff).f q ≫ (c • b) =
        c • relativeForget (filledSmoothBoundaryPair x d n hn) q b := by
    intro b
    apply ModuleCat.hom_ext
    ext z
    rfl
  rw [hs, SC22.relativeIntegration_forget]
  exact absolute_complex_smul x d n hn q c a.val

def absoluteIntegralLinear (q : ℕ) :
    OmegaF x d n hn q →ₗ[ℂ] (AD06.absoluteAdmissible x d n hn).X q ⟶ complexCoeff where
  toFun := SC22.absoluteIntegration x d n hn q
  map_add' := SC22.absoluteIntegration_add x d n hn q
  map_smul' := absolute_complex_smul x d n hn q

def relativeIntegralLinear (q : ℕ) :
    Erel x d n hn q →ₗ[ℂ] (AD06.relativeAdmissible x d n hn).X q ⟶ complexCoeff where
  toFun := SC22.relativeIntegration x d n hn q
  map_add' := SC22.relativeIntegration_add x d n hn q
  map_smul' := relative_complex_smul x d n hn q

abbrev absoluteDifferential (q : ℕ) :=
  coefficientPrecompose ℂ complexCoeff ((AD06.absoluteAdmissible x d n hn).d (q+1) q)
abbrev relativeDifferential (q : ℕ) :=
  coefficientPrecompose ℂ complexCoeff ((AD06.relativeAdmissible x d n hn).d (q+1) q)

theorem absolute_chain (q : ℕ) :
    (absoluteDifferential x d n hn q).comp (absoluteIntegralLinear x d n hn q) =
    (absoluteIntegralLinear x d n hn (q+1)).comp (dFilled x d n hn q) := by
  apply LinearMap.ext
  intro a
  exact SC22.absoluteIntegration_stokes x d n hn q a

theorem relative_chain (q : ℕ) :
    (relativeDifferential x d n hn q).comp (relativeIntegralLinear x d n hn q) =
    (relativeIntegralLinear x d n hn (q+1)).comp (dRel x d n hn q) := by
  apply LinearMap.ext
  intro a
  exact SC22.relativeIntegration_stokes x d n hn q a

theorem absoluteDifferential_sq (q : ℕ) :
    (absoluteDifferential x d n hn (q+1)).comp (absoluteDifferential x d n hn q) = 0 := by
  ext a z
  change a.hom (((AD06.absoluteAdmissible x d n hn).d (q+1) q).hom
    (((AD06.absoluteAdmissible x d n hn).d (q+2) (q+1)).hom z)) = 0
  have hh := ConcreteCategory.congr_hom ((AD06.absoluteAdmissible x d n hn).d_comp_d (q+2) (q+1) q) z
  change ((AD06.absoluteAdmissible x d n hn).d (q+1) q).hom
    (((AD06.absoluteAdmissible x d n hn).d (q+2) (q+1)).hom z) = 0 at hh
  rw [hh, map_zero]

theorem relativeDifferential_sq (q : ℕ) :
    (relativeDifferential x d n hn (q+1)).comp (relativeDifferential x d n hn q) = 0 := by
  ext a z
  change a.hom (((AD06.relativeAdmissible x d n hn).d (q+1) q).hom
    (((AD06.relativeAdmissible x d n hn).d (q+2) (q+1)).hom z)) = 0
  have hh := ConcreteCategory.congr_hom ((AD06.relativeAdmissible x d n hn).d_comp_d (q+2) (q+1) q) z
  change ((AD06.relativeAdmissible x d n hn).d (q+1) q).hom
    (((AD06.relativeAdmissible x d n hn).d (q+2) (q+1)).hom z) = 0 at hh
  rw [hh, map_zero]

abbrev AbsoluteCohomology (q : ℕ) :=
  Cohomology (absoluteDifferential x d n hn) (absoluteDifferential_sq x d n hn) q
abbrev RelativeCohomology (q : ℕ) :=
  Cohomology (relativeDifferential x d n hn) (relativeDifferential_sq x d n hn) q

def absoluteIntegrationH (q : ℕ) : HF x d n hn q →ₗ[ℂ] AbsoluteCohomology x d n hn q :=
  inducedCohomologyMap (dFilled x d n hn) (absoluteDifferential x d n hn)
    (dFilled_sq x d n hn) (absoluteDifferential_sq x d n hn)
    (absoluteIntegralLinear x d n hn) (absolute_chain x d n hn) q

def relativeIntegrationH (q : ℕ) : HRel x d n hn q →ₗ[ℂ] RelativeCohomology x d n hn q :=
  inducedCohomologyMap (dRel x d n hn) (relativeDifferential x d n hn)
    (dRel_sq x d n hn) (relativeDifferential_sq x d n hn)
    (relativeIntegralLinear x d n hn) (relative_chain x d n hn) q

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Global
