import KnotHolonomy.ContractRevision20261109.SourceNativeDiskWinding
noncomputable section
set_option autoImplicit false
open KnotHolonomy.ContractRevision20261109
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
theorem nativeDiskCover_range_iff_winding_dvd (n : ℕ) (r : ℝ)
    (v : puncturedNativeDisk r)
    (g : FundamentalGroup (puncturedNativeDisk r) (nativeDiskCover n r v)) :
    g ∈ (FundamentalGroup.map (nativeDiskCoverMap n r) v).range ↔
      (n : ℤ) ∣ Multiplicative.toAdd (nativeDiskWinding (nativeDiskCover n r v) g) := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨_,nativeDiskWinding_cover_integer n r v a⟩
  · rintro ⟨k,hk⟩
    obtain ⟨a,ha⟩ := (nativeDiskWindingEquiv v).surjective (Multiplicative.ofAdd k)
    change nativeDiskWinding v a = Multiplicative.ofAdd k at ha
    refine ⟨a,(nativeDiskWindingEquiv _).injective ?_⟩
    change nativeDiskWinding _ _ = nativeDiskWinding _ _
    apply Multiplicative.toAdd.injective
    exact (nativeDiskWinding_cover_integer n r v a).trans (by rw [ha]; exact hk.symm)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.nativeDiskCover_range_iff_winding_dvd
