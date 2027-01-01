import SC25SupportNative

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC20Actual SC22 CurrentCoefficients

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn

theorem absoluteIntegration_nativeSupport_zero (O : Set (SC01.Filled x d n))
    (k : ℕ) (a : OmegaF x d n hn k) (hzero : ∀ y ∈ O, a.val y = 0) :
    (SSet.chainComplexMap (nativeSupportPair x d n hn O).hom rationalCoeff).f k ≫
      absoluteIntegration x d n hn k a = 0 := by
  apply cochainOfValues_boundary_zero (nativeSupportPair x d n hn O)
  intro s
  apply simplexIntegral_zero_on_image x d n hn k
  intro w
  exact hzero _ (((TopCat.of O).toSSetObjEquiv (Opposite.op ⦋k⦌) s.val) w).property

def nativeSupportIntegral (O : Set (SC01.Filled x d n)) (k : ℕ)
    (a : OmegaF x d n hn k) (hzero : ∀ y ∈ O, a.val y = 0) :
    RelativeCochain (nativeSupportPair x d n hn O) k :=
  relativeDesc (nativeSupportPair x d n hn O) k (absoluteIntegration x d n hn k a)
    (absoluteIntegration_nativeSupport_zero x d n hn O k a hzero)

theorem nativeSupportIntegral_forget (O : Set (SC01.Filled x d n)) (k : ℕ)
    (a : OmegaF x d n hn k) (hzero : ∀ y ∈ O, a.val y = 0) :
    relativeForget (nativeSupportPair x d n hn O) k (nativeSupportIntegral x d n hn O k a hzero) =
      absoluteIntegration x d n hn k a :=
  relativeDesc_forget _ _ _ _

theorem nativeSupportIntegral_closed (O : Set (SC01.Filled x d n)) (k : ℕ)
    (a : Erel x d n hn k) (hzero : ∀ y ∈ O, a.val.val y = 0)
    (ha : dRel x d n hn k a = 0) :
    relativeCochainD (nativeSupportPair x d n hn O) k
      (nativeSupportIntegral x d n hn O k a.val hzero) = 0 := by
  apply (cancel_epi (((nativeSupportPair x d n hn O).chainComplexπ rationalCoeff).f (k+1))).mp
  rw [comp_zero]
  change relativeForget (nativeSupportPair x d n hn O) (k+1)
    (relativeCochainD (nativeSupportPair x d n hn O) k
      (nativeSupportIntegral x d n hn O k a.val hzero)) = 0
  rw [relativeForget_d,nativeSupportIntegral_forget]
  change cochainD (actualSmoothSingular x d n hn) k (absoluteIntegration x d n hn k a.val) = 0
  rw [absoluteIntegration_stokes]
  have hda := congrArg Subtype.val ha
  change dFilled x d n hn k a.val = 0 at hda
  rw [hda]
  exact map_zero (absoluteIntegrationLinear x d n hn (k+1))

theorem smoothEnlargeMap_quotient (O : Set (SC01.Filled x d n))
    (hBO : GC01.actualBoundary x d n hn ⊆ O) (k : ℕ) :
    ((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff).f k ≫
      (SSetPair.chainComplexMap (smoothEnlargeMap x d n hn O hBO) rationalCoeff).f k =
        ((nativeSupportPair x d n hn O).chainComplexπ rationalCoeff).f k := by
  have h := SSetPair.chainComplexπ_naturality rationalCoeff (smoothEnlargeMap x d n hn O hBO)
  change ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map (𝟙 _) ≫ _ = _ at h
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at h
  exact congrArg (fun f => f.f k) h.symm

theorem nativeSupportIntegral_from_relative (O : Set (SC01.Filled x d n))
    (hBO : GC01.actualBoundary x d n hn ⊆ O) (k : ℕ)
    (a : Erel x d n hn k) (hzero : ∀ y ∈ O, a.val.val y = 0) :
    (SSetPair.chainComplexMap (smoothEnlargeMap x d n hn O hBO) rationalCoeff).f k ≫
      nativeSupportIntegral x d n hn O k a.val hzero = relativeIntegration x d n hn k a := by
  apply (cancel_epi (((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff).f k)).mp
  rw [← Category.assoc,smoothEnlargeMap_quotient]
  exact (nativeSupportIntegral_forget x d n hn O k a.val hzero).trans
    (relativeIntegration_forget x d n hn k a).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
