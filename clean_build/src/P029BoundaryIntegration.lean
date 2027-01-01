import P029BoundarySimplexOriginal
import P029BoundaryNaturality

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16384
open Set Function Manifold CategoryTheory CategoryTheory.Limits
open scoped ContDiff Manifold Topology Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Boundary
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SC01 SC20Actual GC01 P022Homological P029Global
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local notation "B" => SC01.Boundary x d n hn
local notation "F" => SC01.Filled x d n
local instance : ChartedSpace (Fin 3 → ℝ) B := actualBoundaryChartedSpace x d n hn
local instance : IsManifold 𝓘(ℝ,Fin 3 → ℝ) ∞ B := actualBoundary_smoothAtlas x d n hn
local instance : ∀q,AddCommGroup (OmegaF x d n hn q) := filledGroups x d n hn
local instance : ∀q,Module ℂ (OmegaF x d n hn q) := filledMods x d n hn
local instance : ∀q,AddCommGroup (OmegaB x d n hn q) := boundaryGroups x d n hn
local instance : ∀q,Module ℂ (OmegaB x d n hn q) := boundaryMods x d n hn

abbrev boundaryChains := (nativeBoundary x d n hn).chainComplex rationalCoeff
abbrev BoundaryCochain (q : ℕ) := (boundaryChains x d n hn).X q ⟶ complexCoeff

/-- Actual integral on the unchanged original boundary-valued admissible
simplex, with the original coefficient integral and alternating face convention. -/
def integral (q : ℕ) (a : OmegaB x d n hn q) : BoundaryCochain x d n hn q :=
  SC22.cochainOfValues (nativeBoundary x d n hn) q (fun s =>
    P029BoundaryAnalytic.simplexIntegral B q (simplex x d n hn q s)
      (simplex_smooth x d n hn q s) a)

theorem integral_add (q : ℕ) (a b : OmegaB x d n hn q) :
    integral x d n hn q (a+b) = integral x d n hn q a+integral x d n hn q b := by
  apply SSet.chainComplex_hom_ext
  intro s
  simp only [integral,Preadditive.comp_add,SC22.ι_cochainOfValues]
  apply ModuleCat.hom_ext
  ext r
  change r.down • P029BoundaryAnalytic.simplexIntegral B q _ _ (a+b) =
    r.down • P029BoundaryAnalytic.simplexIntegral B q _ _ a+
      r.down • P029BoundaryAnalytic.simplexIntegral B q _ _ b
  rw [P029BoundaryAnalytic.simplexIntegral_add,smul_add]

theorem integral_smul (q : ℕ) (c : ℂ) (a : OmegaB x d n hn q) :
    integral x d n hn q (c • a) = c • integral x d n hn q a := by
  apply SSet.chainComplex_hom_ext
  intro s
  have hs : (nativeBoundary x d n hn).ιChainComplex s ≫ (c • integral x d n hn q a) =
      c • ((nativeBoundary x d n hn).ιChainComplex s ≫ integral x d n hn q a) := by
    apply ModuleCat.hom_ext
    ext r
    rfl
  rw [hs]
  simp only [integral,SC22.ι_cochainOfValues]
  apply ModuleCat.hom_ext
  ext r
  change r.down • P029BoundaryAnalytic.simplexIntegral B q _ _ (c • a) =
    c • (r.down • P029BoundaryAnalytic.simplexIntegral B q _ _ a)
  rw [P029BoundaryAnalytic.simplexIntegral_smul,smul_comm]

def integralLinear (q : ℕ) : OmegaB x d n hn q →ₗ[ℂ] BoundaryCochain x d n hn q where
  toFun := integral x d n hn q
  map_add' := integral_add x d n hn q
  map_smul' := integral_smul x d n hn q

abbrev differential (q : ℕ) :=
  coefficientPrecompose ℂ complexCoeff ((boundaryChains x d n hn).d (q+1) q)

theorem integral_stokes (q : ℕ) (a : OmegaB x d n hn q) :
    differential x d n hn q (integral x d n hn q a) =
      integral x d n hn (q+1) (dBoundary x d n hn q a) := by
  apply SC22.cochainOfValues_d
  intro s
  have h := P029BoundaryAnalytic.simplexIntegral_stokes B q
    (simplex x d n hn (q+1) s) (simplex_smooth x d n hn (q+1) s) a
  simpa only [simplex_face,IF03.faceSign,SC01.dBoundary,SimplicialObject.δ] using h

theorem integral_chain (q : ℕ) :
    (differential x d n hn q).comp (integralLinear x d n hn q) =
      (integralLinear x d n hn (q+1)).comp (dBoundary x d n hn q) :=
  LinearMap.ext (integral_stokes x d n hn q)

theorem differential_square (q : ℕ) :
    (differential x d n hn (q+1)).comp (differential x d n hn q)=0 := by
  apply LinearMap.ext
  intro a
  apply ModuleCat.hom_ext
  ext z
  change a.hom (((boundaryChains x d n hn).d (q+1) q).hom
    (((boundaryChains x d n hn).d (q+2) (q+1)).hom z))=0
  have h := ConcreteCategory.congr_hom ((boundaryChains x d n hn).d_comp_d (q+2) (q+1) q) z
  change ((boundaryChains x d n hn).d (q+1) q).hom
    (((boundaryChains x d n hn).d (q+2) (q+1)).hom z)=0 at h
  rw [h,map_zero]

abbrev BoundaryCohomology (q : ℕ) := Cohomology (differential x d n hn) (differential_square x d n hn) q

def integrationH (q : ℕ) : HB x d n hn q →ₗ[ℂ] BoundaryCohomology x d n hn q :=
  inducedCohomologyMap (dBoundary x d n hn) (differential x d n hn)
    (dBoundary_sq x d n hn) (differential_square x d n hn)
    (integralLinear x d n hn) (integral_chain x d n hn) q

def restriction (q : ℕ) :
    ((AD06.absoluteAdmissible x d n hn).X q ⟶ complexCoeff) →ₗ[ℂ] BoundaryCochain x d n hn q :=
  coefficientPrecompose ℂ complexCoeff
    ((SSet.chainComplexMap (filledSmoothBoundaryPair x d n hn).hom rationalCoeff).f q)

theorem restriction_chain (q : ℕ) :
    (differential x d n hn q).comp (restriction x d n hn q) =
      (restriction x d n hn (q+1)).comp (absoluteDifferential x d n hn q) := by
  apply LinearMap.ext
  intro a
  apply ModuleCat.hom_ext
  ext z
  have h := ConcreteCategory.congr_hom
    ((SSet.chainComplexMap (filledSmoothBoundaryPair x d n hn).hom rationalCoeff).comm (q+1) q) z
  exact congrArg a.hom h.symm

/-- Tangential trace and boundary-chain restriction use the actual inclusion,
and their coefficient integrals agree pointwise on every original generator. -/
theorem simplexIntegral_trace (q : ℕ) (s : (nativeBoundary x d n hn) _⦋q⦌)
    (a : OmegaF x d n hn q) :
    P029BoundaryAnalytic.simplexIntegral B q (simplex x d n hn q s)
      (simplex_smooth x d n hn q s) (tangentialTrace x d n hn q a) =
      SC22R1.simplexIntegral x d n hn q (ambientSimplex x d n hn q s).val
        (ambientSimplex x d n hn q s).property a := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact (P029BoundaryNaturality.simplexIntegral_natural_of_pointwise B F
    Subtype.val (actualBoundary_inclusion_smooth x d n hn) q
    (simplex x d n hn q s) (ambientSimplex x d n hn q s).val
    (simplex_smooth x d n hn q s) (ambientSimplex x d n hn q s).property
    (fun y hy => (simplex_point x d n hn q s (SC22R1.affineSimplexPoint q y hy)).symm) a).trans
    (P023LocalIntegration.original_simplexIntegral x d n hn q
      (ambientSimplex x d n hn q s).val (ambientSimplex x d n hn q s).property a)

theorem integral_trace (q : ℕ) (a : OmegaF x d n hn q) :
    integralLinear x d n hn q (tangentialTrace x d n hn q a) =
      restriction x d n hn q (absoluteIntegralLinear x d n hn q a) := by
  change integral x d n hn q (tangentialTrace x d n hn q a) =
    cochainPullback (filledSmoothBoundaryPair x d n hn).hom q (SC22.absoluteIntegration x d n hn q a)
  have h := SC22.cochainOfValues_natural (filledSmoothBoundaryPair x d n hn).hom q
    (fun s => SC22R1.simplexIntegral x d n hn q s.val s.property a)
  refine Eq.trans ?_ h.symm
  apply SC22.cochainOfValues_congr
  intro s
  exact simplexIntegral_trace x d n hn q s a

def restrictionH (q : ℕ) : AbsoluteCohomology x d n hn q →ₗ[ℂ] BoundaryCohomology x d n hn q :=
  inducedCohomologyMap (absoluteDifferential x d n hn) (differential x d n hn)
    (absoluteDifferential_sq x d n hn) (differential_square x d n hn)
    (restriction x d n hn) (restriction_chain x d n hn) q

theorem integrationH_trace (q : ℕ) (a : HF x d n hn q) :
    integrationH x d n hn q (traceCohomology x d n hn q a) =
      restrictionH x d n hn q (absoluteIntegrationH x d n hn q a) := by
  refine Quotient.inductionOn' a ?_
  intro z
  change (Boundaries (differential x d n hn) (differential_square x d n hn) q).mkQ
      ⟨integralLinear x d n hn q (tangentialTrace x d n hn q z.val),_⟩ =
    (Boundaries (differential x d n hn) (differential_square x d n hn) q).mkQ
      ⟨restriction x d n hn q (absoluteIntegralLinear x d n hn q z.val),_⟩
  congr 1
  exact Subtype.ext (integral_trace x d n hn q z.val)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Boundary
