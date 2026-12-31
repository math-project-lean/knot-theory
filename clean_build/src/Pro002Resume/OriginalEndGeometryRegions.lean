import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder

noncomputable section
open Set Function
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

namespace Pro002Resume.OriginalEndGeometryRegions
universe u

/-- The original Raw geometry's own two open far ends, retaining their exact
original point membership. This isolates the topological part of the
existing product-measure supplier for subsequent geometric calculations. -/
theorem original_Raw_geometry_has_its_same_open_end_regions
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    ∃ region : Bool → Set (ASDGeometry.Complement S.completion),
      (∀ side, IsOpen (region side)) ∧
      (∀ side (q : ASDGeometry.Complement S.completion),
        q ∈ region side ↔
          ∃ (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
            (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
              Set.range (Completion.surfaceMap disk)),
            1 < p.2.val ∧ ASDGeometry.endPoint S.completion side p hp = q) := by
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  have hEnds :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure
      S hGeom
  dsimp only at hEnds
  let region := Classical.choose hEnds
  have hEnds₁ := Classical.choose_spec hEnds
  have hEnds₂ := Classical.choose_spec hEnds₁
  have hData := Classical.choose_spec hEnds₂
  exact ⟨region,hData.2.2.1,hData.2.2.2.1⟩

end Pro002Resume.OriginalEndGeometryRegions
