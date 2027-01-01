import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualSupportShortExact
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05SupportMayerVietorisTransport
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open DG01 DG01.RationalCap
variable {X : Type} [TopologicalSpace X] (K L : Set X) (hK : IsClosed K) (hL : IsClosed L)
local notation "S" => actualSmallSupportRow K L
local notation "E" => actualSmallSupportRow_shortExact K L

def nativeSupportBoundary (n : ℕ) : supportH (n+1) (K ∩ L) ⟶ supportH n (K ∪ L) :=
  (actualAmbientSupportHomologyIso K L hK hL (n+1)).inv ≫ (E).δ (n+1) n rfl

include hK hL in
/-- In any degree, vanishing on the overlap one degree higher gives
restriction injectivity on the actual union pair (expressed here before
the homology biproduct coordinates are taken). -/
theorem nativeSupportRestriction_mono_of_overlap_zero (n : ℕ)
    (h : Subsingleton (supportH (n+1) (K ∩ L))) :
    Mono (HomologicalComplex.homologyMap (nativeChainT K L) n) := by
  let I := actualAmbientSupportHomologyIso K L hK hL (n+1)
  have hz : IsZero ((S).X₃.homology (n+1)) := by
    letI := h
    exact (ModuleCat.isZero_of_subsingleton (supportH (n+1) (K ∩ L))).of_iso I
  exact ((E).homology_exact₁ (n+1) n rfl).mono_g (hz.eq_of_src _ _)

#print axioms nativeSupportBoundary
#print axioms nativeSupportRestriction_mono_of_overlap_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
