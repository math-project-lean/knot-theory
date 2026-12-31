import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthPeripheralPhase

/-! A common genuine parameter neighborhood of birth supports real smooth
meridian and geometric-longitude angles. It is derived from the analytic
meridian germ and the actual commuting peripheral representation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.ReferenceConnection
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- Analytic order omega at zero gives one open neighborhood with genuine
infinite differentiability; pointwise C-infinity alone is not used to claim it. -/
theorem exists_birthPhaseAngle_smooth_neighborhood (m : ℕ) (hm : 2 ≤ m) :
    ∃ V : Set (birthParameterOpen m hm), IsOpen V ∧ birthParameterZero m hm ∈ V ∧
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : birthParameterOpen m hm => birthPhaseAngle m t.val) V := by
  obtain ⟨s, hs, hθ⟩ := (birthPhaseAngle_contDiffAt_zero m hm).contDiffOn
    (m := ∞) (by simp) (by intro _; rfl)
  obtain ⟨v, hvs, hv, h0⟩ := mem_nhds_iff.mp hs
  refine ⟨Subtype.val ⁻¹' v, hv.preimage continuous_subtype_val, h0, ?_⟩
  intro t ht
  have hAt : ContDiffAt ℝ ∞ (birthPhaseAngle m) t.val :=
    ((hθ.mono hvs) t.val ht).contDiffAt (hv.mem_nhds ht)
  exact ((contMDiffAt_subtype_iff (U := birthParameterOpen m hm)
    (f := birthPhaseAngle m)).mpr hAt.contMDiffAt).contMDiffWithinAt

variable (K : Representative) (b : Complement K) (m : ℕ) (hm : 2 ≤ m)
  (e : FundamentalGroup (Complement K) b ≃* Family.CPresentation.Presented m)
  (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K)
  (η : Path.Homotopic.Quotient b (radialTubePoint K r hr hrR (1, 1)))
  (hμ : e (basedRadialMeridian K b r hr hrR 1 η) = Family.CPresentation.meridian m)

include hμ in
/-- The two angles live on one actual open neighborhood of the signed birth
parameter. Their full SU2 values are exactly the actual based peripheral images. -/
theorem exists_birth_collarAngles :
    ∃ V : TopologicalSpace.Opens (birthParameterOpen m hm), birthParameterZero m hm ∈ V ∧
      ∃ α : birthParameterOpen m hm → ℝ,
        ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ α V ∧
        ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : birthParameterOpen m hm => birthPhaseAngle m t.val) V ∧
        (∀ t, Family.SU2Characters.meridian (α t) = birthComplementRepresentation K b m hm e t
          (radialPeripheralHom K b r hr hrR η peripheralLongitudeTorusClass)) ∧
        ∀ t, Family.SU2Characters.meridian (birthPhaseAngle m t.val) =
          birthComplementRepresentation K b m hm e t (basedRadialMeridian K b r hr hrR 1 η) := by
  obtain ⟨Vθ, hVθ, h0θ, hθ⟩ := exists_birthPhaseAngle_smooth_neighborhood m hm
  obtain ⟨Vα, hVα, h0α, α, hα, hαval⟩ :=
    exists_birth_radialLongitudeAngle K b m hm e r hr hrR η hμ (birthParameterZero m hm)
  refine ⟨⟨Vθ ∩ Vα, hVθ.inter hVα⟩, ⟨h0θ, h0α⟩, α,
    hα.mono inter_subset_right, hθ.mono inter_subset_left, hαval, ?_⟩
  intro t
  exact (birthComplementRepresentation_basedRadialMeridian K b m hm e r hr hrR η hμ t).symm

end KnotHolonomy.Dots.Development.FlatCorrespondence
