import KnotHolonomy.ProofExecution20261021.Task0304ActualProductBallMeridianIso

/-!
Actual M199 product-ball patches form a neighborhood basis at a physical
normal-zero point. All patch sets are literal subsets of E4, with its actual
topology. The coordinate equivalence need only be continuous linear; no
isometry, preselected radius, or patch-containment provider is assumed.

Validation and independent-review status is recorded in external batch
receipts. This source alone makes no canonical-adoption claim.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function
open scoped Topology
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualProductPatchBasis

open KnotHolonomy.Geometry SurfaceLocalGeometry
open Task0304ActualProductBallMeridianIso

/-- Every actual open neighborhood of the normal-zero centre contains an
actual M199 product-ball patch with that centre. -/
theorem exists_productBallData_patch_subset
    (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (a : Plane) (ha : (a,0) ∈ E.target)
    (O : Set SphereChart.E4) (hO : IsOpen O) (haO : E.symm (a,0) ∈ O) :
    ∃ D : ProductBallData c E a,
      E.symm (a,0) ∈ patchSet c E a D ∧
      IsOpen (patchSet c E a D) ∧ patchSet c E a D ⊆ O := by
  let F : Plane × ℂ → Plane × Plane := fun q => (q.1,c.symm q.2)
  let U : Set (Plane × Plane) := E.target ∩ E.symm ⁻¹' O
  have hF : Continuous F :=
    continuous_fst.prodMk (c.symm.continuous.comp continuous_snd)
  have hU : IsOpen U := E.isOpen_inter_preimage_symm hO
  have hopen : IsOpen (F ⁻¹' U) := hU.preimage hF
  have hcenter : (a,(0 : ℂ)) ∈ F ⁻¹' U := by
    change (a,c.symm (0 : ℂ)) ∈ E.target ∧ E.symm (a,c.symm (0 : ℂ)) ∈ O
    simpa only [map_zero] using And.intro ha haO
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hopen (a,0) hcenter
  let D : ProductBallData c E a :=
    { ρ := r
      η := r
      tangent_positive := hr
      normal_positive := hr
      target := by
        intro v hv z hz
        have hvz : (v,z) ∈ Metric.ball (a,(0 : ℂ)) r := by
          rw [← ball_prod_same]
          exact ⟨hv,hz⟩
        exact (hsub hvz).1 }
  refine ⟨D,patch_center_mem c E a D,patchSet_isOpen c E a D,?_⟩
  intro y hy
  have hyz : ((E y).1,c ((E y).2)) ∈ Metric.ball (a,(0 : ℂ)) r := by
    rw [← ball_prod_same]
    exact ⟨hy.2.1,hy.2.2⟩
  have hinv : E.symm ((E y).1,c.symm (c ((E y).2))) ∈ O := (hsub hyz).2
  have hcoords : E.symm ((E y).1,c.symm (c ((E y).2))) = y := by
    simpa only [c.symm_apply_apply,Prod.eta] using E.left_inv hy.1
  rwa [hcoords] at hinv

/-- A neighborhood can be refined inside any previously chosen actual patch,
without comparing normal coordinates by an isometry or accepting radii as a
containment provider. -/
theorem exists_productBallData_patch_refinement
    (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (a : Plane) (D : ProductBallData c E a)
    (O : Set SphereChart.E4) (hO : IsOpen O) (haO : E.symm (a,0) ∈ O) :
    ∃ D' : ProductBallData c E a,
      E.symm (a,0) ∈ patchSet c E a D' ∧
      IsOpen (patchSet c E a D') ∧
      patchSet c E a D' ⊆ patchSet c E a D ∩ O := by
  have htarget : (a,(0 : Plane)) ∈ E.target := by
    simpa only [map_zero] using
      D.target a (Metric.mem_ball_self D.tangent_positive)
        0 (Metric.mem_ball_self D.normal_positive)
  exact exists_productBallData_patch_subset c E a htarget
    (patchSet c E a D ∩ O) ((patchSet_isOpen c E a D).inter hO)
    ⟨patch_center_mem c E a D,haO⟩

/-- The same basis statement at any actual source point on the normal-zero
section. The point and its chart coordinates are not replaced by an abstract
carrier or a separately supplied local model. -/
theorem exists_productBallData_patch_subset_at_zero
    (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (y : SphereChart.E4) (hy : y ∈ E.source) (hzero : (E y).2 = 0)
    (O : Set SphereChart.E4) (hO : IsOpen O) (hyO : y ∈ O) :
    ∃ D : ProductBallData c E (E y).1,
      y ∈ patchSet c E (E y).1 D ∧
      IsOpen (patchSet c E (E y).1 D) ∧ patchSet c E (E y).1 D ⊆ O := by
  have htarget : ((E y).1,(0 : Plane)) ∈ E.target := by
    simpa only [← hzero,Prod.eta] using E.map_source hy
  have hinv : E.symm ((E y).1,(0 : Plane)) = y := by
    simpa only [← hzero,Prod.eta] using E.left_inv hy
  obtain ⟨D,hcenter,hopen,hsub⟩ :=
    exists_productBallData_patch_subset c E (E y).1 htarget O hO
      (by simpa only [hinv] using hyO)
  exact ⟨D,by simpa only [hinv] using hcenter,hopen,hsub⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualProductPatchBasis