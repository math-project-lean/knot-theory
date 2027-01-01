import P032TE02GlobalDuality
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11ForgetSupport
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11CompactHomeomorph

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE02
open PD03Reentry1024 PD07Reentry1056 PD08Reentry1057 PD10 PD11 DG01 DG01.RationalCap

/-- The projection by the empty denominator, dualized on the actual
singular chain complex. Its hom is precisely forget-support at `univ`. -/
def univSupportForgetIso (Y : TopCat.{0}) (q : ℕ) :
    supportCohomology Y coeff univ q ≅ TopCat.singularCohomology coeff ℚ coeff Y q :=
  (HomologicalComplex.homologyFunctor _ _ q).mapIso
    ((TauCeti.ChainComplex.linearYonedaFunctor ℚ coeff).mapIso
      (PD06.univProjChainIso Y).op)

theorem univSupportForgetIso_hom (Y : TopCat.{0}) (q : ℕ) :
    (univSupportForgetIso Y q).hom = supportForget Y univ q := rfl

/-- On a compact original space the genuine direct-limit forget map is
an isomorphism: the top compact support is cofinal, and its relative
denominator is empty. -/
def closedCompactForgetEquiv (Y : TopCat.{0}) [CompactSpace Y] (q : ℕ) :
    compactSupportCohomology Y coeff q ≃ₗ[ℚ]
      TopCat.singularCohomology coeff ℚ coeff Y q :=
  supportColimitEquiv Y coeff q (fun K => (supportForget Y K.val q).hom)
    (supportForget_natural Y q) (by
      intro K
      refine ⟨⟨univ,isCompact_univ⟩,subset_univ _,?_⟩
      exact (univSupportForgetIso Y q).toLinearEquiv.bijective)

theorem closedCompactForgetEquiv_map (Y : TopCat.{0}) [CompactSpace Y] (q : ℕ) :
    (closedCompactForgetEquiv Y q).toLinearMap = compactSupportForget Y q := rfl

/-- The full-open subtype is transported by its literal inclusion. -/
def univHomologyEquiv (Y : TopCat.{0}) (q : ℕ) :
    ordinaryOpenH Y univ q ≃ₗ[ℚ] (awQChains Y).homology q :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj coeff).mapIso
    (TopCat.isoOfHomeo (X:=TopCat.of (univ : Set Y)) (Y:=Y)
      (Homeomorph.Set.univ Y))).toLinearEquiv

theorem univHomologyEquiv_map (Y : TopCat.{0}) (q : ℕ) :
    (univHomologyEquiv Y q).toLinearMap =
      (HomologicalComplex.homologyMap (qPush (subsetPair Y univ).hom) q).hom := rfl

/-- Ordinary cohomology is identified with full-open compact support
using only the actual forget map and the full-open inclusion. -/
def ordinaryToFullOpenCompact (Y : TopCat.{0}) [CompactSpace Y] (q : ℕ) :
    TopCat.singularCohomology coeff ℚ coeff Y q ≃ₗ[ℚ] OpenCompactH Y univ q :=
  (closedCompactForgetEquiv Y q).symm.trans
    (compactHomeomorph (Homeomorph.Set.univ Y).symm q)

/-- This is the actual PD08 cap, with its literal full-open domain and
codomain transported to ordinary cohomology and homology. -/
def originalClosedCap (Y : TopCat.{0}) [T2Space Y] [CompactSpace Y]
    (p q : ℕ) (v : (awQChains Y).homology (p+q)) :
    TopCat.singularCohomology coeff ℚ coeff Y p →ₗ[ℚ] (awQChains Y).homology q :=
  (univHomologyEquiv Y q).toLinearMap.comp
    ((actualLocalGradedCompactCap Y univ isOpen_univ p q v).comp
      (ordinaryToFullOpenCompact Y p).toLinearMap)

theorem originalClosedCap_bijective (Y : TopCat.{0}) [T2Space Y] [CompactSpace Y]
    (p q : ℕ) (v : (awQChains Y).homology (p+q))
    (h : Function.Bijective (actualLocalGradedCompactCap Y univ isOpen_univ p q v)) :
    Function.Bijective (originalClosedCap Y p q v) :=
  (univHomologyEquiv Y q).bijective.comp (h.comp (ordinaryToFullOpenCompact Y p).bijective)

open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GP01 Geometry.GP02 Geometry.GP03 PD06 TE01
attribute [local instance] quotientTopology
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Sigma" => OriginalSigma x d S.completion
local instance closedCapSurfaceT2Space : T2Space Sigma :=
  originalSigmaHausdorff x d S.completion
local instance closedCapSurfaceCompactSpace : CompactSpace Sigma :=
  originalSigma_compact x d S.completion

theorem actual_original_surface_PD :
    Function.Bijective (originalClosedCap (TopCat.of Sigma) 0 2 (surfaceFundamentalClass x d n S)) ∧
    Function.Bijective (originalClosedCap (TopCat.of Sigma) 1 1 (surfaceFundamentalClass x d n S)) ∧
    Function.Bijective (originalClosedCap (TopCat.of Sigma) 2 0 (surfaceFundamentalClass x d n S)) := by
  obtain ⟨h0,h1,h2⟩ := original_surface_cap_bijections x d n S
  exact ⟨originalClosedCap_bijective _ 0 2 _ h0,
    originalClosedCap_bijective _ 1 1 _ h1,originalClosedCap_bijective _ 2 0 _ h2⟩

def actualSurfaceD0 : TopCat.singularCohomology coeff ℚ coeff (TopCat.of Sigma) 0 ≃ₗ[ℚ]
    AbsoluteH Sigma 2 :=
  LinearEquiv.ofBijective (originalClosedCap _ 0 2 (surfaceFundamentalClass x d n S))
    (actual_original_surface_PD x d n S).1

def actualSurfaceD1 : TopCat.singularCohomology coeff ℚ coeff (TopCat.of Sigma) 1 ≃ₗ[ℚ]
    AbsoluteH Sigma 1 :=
  LinearEquiv.ofBijective (originalClosedCap _ 1 1 (surfaceFundamentalClass x d n S))
    (actual_original_surface_PD x d n S).2.1

def actualSurfaceD2 : TopCat.singularCohomology coeff ℚ coeff (TopCat.of Sigma) 2 ≃ₗ[ℚ]
    AbsoluteH Sigma 0 :=
  LinearEquiv.ofBijective (originalClosedCap _ 2 0 (surfaceFundamentalClass x d n S))
    (actual_original_surface_PD x d n S).2.2

#print axioms closedCompactForgetEquiv
#print axioms actual_original_surface_PD
#print axioms actualSurfaceD0
#print axioms actualSurfaceD1
#print axioms actualSurfaceD2
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE02
