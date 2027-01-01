import KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalSupportBundle

/-!
The actual normal tube retracts along the SAME original normal quotient
fibers.  Scaling is intrinsic on that vector bundle, and the existing
uniform-radius theorem proves that every intermediate point remains in
the source of the SAME actual relative normal homeomorphism.  No global
product trivialization, replacement tube, or new normal metric is chosen.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle
open KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalMetric
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalSmoothInverse
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalRadius
open KnotHolonomy.ContractRevision20261026.NativeActualUniformNormalSupport

namespace KnotHolonomy.ContractRevision20261029.ActualNormalTubeRadialDeformation
variable {K : Representative} {d : ImmersedDisk K} (G : Geometry d)
local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ,Model 2))
local instance : TopologicalSpace (ActualNormalTotalSpace G) := actualNormalTotalTopology G
local instance : FiberBundle (Model 2) (ActualNormalQuotient G) := actualNormalFiberBundle G
local instance : VectorBundle ℝ (Model 2) (ActualNormalQuotient G) := actualNormalVectorBundle G
local instance : letI := G.surfaceCharts;
    ContMDiffVectorBundle ∞ (Model 2) (ActualNormalQuotient G) (𝓡 2) := by
  letI := G.surfaceCharts
  exact actualNormalContMDiffVectorBundle G

/-- Intrinsic scalar multiplication in the original normal quotient fiber. -/
def normalScale (t : ℝ) (q : ActualNormalTotalSpace G) : ActualNormalTotalSpace G :=
  TotalSpace.mk' (Model 2) q.proj (t • q.snd)

theorem normalScale_proj (t : ℝ) (q : ActualNormalTotalSpace G) :
    (normalScale G t q).proj = q.proj := rfl

theorem normalScale_zero (q : ActualNormalTotalSpace G) :
    normalScale G 0 q = zeroSection (Model 2) (ActualNormalQuotient G) q.proj := by
  cases q
  simp only [normalScale, zero_smul]
  rfl

theorem normalScale_one (q : ActualNormalTotalSpace G) : normalScale G 1 q = q := by
  cases q
  simp only [normalScale, one_smul]

theorem normalScale_mul (s t : ℝ) (q : ActualNormalTotalSpace G) :
    normalScale G s (normalScale G t q) = normalScale G (s * t) q := by
  cases q
  simp only [normalScale, smul_smul]

/-- Exact homogeneity of the ORIGINAL relative normal radius. -/
theorem actualRelativeNormalRadius_scale (t : ℝ) (q : ActualNormalTotalSpace G) :
    actualRelativeNormalRadius G (normalScale G t q) =
      |t| * actualRelativeNormalRadius G q := by
  change Real.sqrt (actualRelativeNormalMetric G q.proj (t • q.snd) (t • q.snd)) =
    |t| * Real.sqrt (actualRelativeNormalMetric G q.proj q.snd q.snd)
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [show t * (t * actualRelativeNormalMetric G q.proj q.snd q.snd) =
    t^2 * actualRelativeNormalMetric G q.proj q.snd q.snd by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

/-- Smoothness of joint scaling is proved in the existing bundle charts. -/
theorem normalScale_contMDiff :
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ContMDiff (𝓘(ℝ,ℝ).prod IN) IN ∞
      (fun z : ℝ × ActualNormalTotalSpace G => normalScale G z.1 z.2) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro z0
  let e := trivializationAt (Model 2) (ActualNormalQuotient G) z0.2.proj
  have he : z0.2.proj ∈ e.baseSet :=
    mem_baseSet_trivializationAt (Model 2) (ActualNormalQuotient G) z0.2.proj
  have hs : ContMDiffAt (𝓘(ℝ,ℝ).prod IN) IN ∞
      (fun z : ℝ × ActualNormalTotalSpace G => z.2) z0 := contMDiff_snd.contMDiffAt
  have hcoords := (e.contMDiffAt_iff (e.mem_source.mpr he)).mp hs
  apply (e.contMDiffAt_iff
    (f := fun z : ℝ × ActualNormalTotalSpace G => normalScale G z.1 z.2) (x₀ := z0)
    (show normalScale G z0.1 z0.2 ∈ e.source from
    e.mem_source.mpr he)).mpr
  refine ⟨hcoords.1, ?_⟩
  apply (contMDiff_fst.contMDiffAt.smul hcoords.2).congr_of_eventuallyEq
  filter_upwards [hcoords.1.continuousAt.eventually
    (e.open_baseSet.mem_nhds he)] with z hz
  exact (e.linear ℝ hz).map_smul z.1 z.2.snd

theorem normalScale_mem_closedDisk (r t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (q : ActualNormalTotalSpace G) (hq : q ∈ actualNormalClosedDisk G r) :
    normalScale G t q ∈ actualNormalClosedDisk G r := by
  change actualRelativeNormalRadius G (normalScale G t q) ≤ r
  rw [actualRelativeNormalRadius_scale, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (actualRelativeNormalRadius_nonneg G q) ht.2).trans hq

theorem normalScale_mem_actualSource (r : ℝ) (hr : r ≤ actualUniformNormalRadius G)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (q : ActualNormalTotalSpace G) (hq : q ∈ actualNormalClosedDisk G r) :
    normalScale G t q ∈ (actualRelativeNormalHomeomorph G).source :=
  (actualNormalClosedDisk_subset_strongNormalCore G r hr
    (normalScale_mem_closedDisk G r t ht q hq)).1

theorem closedDiskImage_subset_actualTarget (r : ℝ)
    (hr : r ≤ actualUniformNormalRadius G) :
    actualNormalClosedDiskImage G r ⊆ (actualRelativeNormalHomeomorph G).target := by
  rintro x ⟨q,hq,rfl⟩
  exact (actualRelativeNormalHomeomorph G).map_source
    (actualNormalClosedDisk_subset_strongNormalCore G r hr hq).1

theorem actualInverse_mem_closedDisk (r : ℝ) (hr : r ≤ actualUniformNormalRadius G)
    (x : Ambient d) (hx : x ∈ actualNormalClosedDiskImage G r) :
    (actualRelativeNormalHomeomorph G).symm x ∈ actualNormalClosedDisk G r := by
  rcases hx with ⟨q,hq,rfl⟩
  rw [(actualRelativeNormalHomeomorph G).left_inv
    (actualNormalClosedDisk_subset_strongNormalCore G r hr hq).1]
  exact hq

/-- The genuine normal-bundle base projection after the original tube inverse. -/
def actualTubeRetraction (x : Ambient d) : Surface d :=
  ((actualRelativeNormalHomeomorph G).symm x).proj

/-- The same ambient tube point with its actual normal vector scaled by t. -/
def actualTubeDeformation (t : ℝ) (x : Ambient d) : Ambient d :=
  actualRelativeNormalHomeomorph G
    (normalScale G t ((actualRelativeNormalHomeomorph G).symm x))

theorem actualTubeDeformation_zero (x : Ambient d) :
    actualTubeDeformation G 0 x = surfaceMap d (actualTubeRetraction G x) := by
  rw [actualTubeDeformation, normalScale_zero]
  exact (actualRelativeNormalHomeomorph_properties G).2.2.2.2.2.2.2.1 _ |>.2

theorem actualTubeDeformation_one (x : Ambient d)
    (hx : x ∈ (actualRelativeNormalHomeomorph G).target) :
    actualTubeDeformation G 1 x = x := by
  rw [actualTubeDeformation, normalScale_one]
  exact (actualRelativeNormalHomeomorph G).right_inv hx

theorem actualTubeRetraction_surface (p : Surface d) :
    actualTubeRetraction G (surfaceMap d p) = p := by
  have hz := (actualRelativeNormalHomeomorph_properties G).2.2.2.2.2.2.2.1 p
  unfold actualTubeRetraction
  rw [← hz.2, (actualRelativeNormalHomeomorph G).left_inv hz.1]
  rfl

theorem actualTubeDeformation_surface (t : ℝ) (p : Surface d) :
    actualTubeDeformation G t (surfaceMap d p) = surfaceMap d p := by
  have hz := (actualRelativeNormalHomeomorph_properties G).2.2.2.2.2.2.2.1 p
  unfold actualTubeDeformation
  rw [← hz.2, (actualRelativeNormalHomeomorph G).left_inv hz.1]
  have hs : normalScale G t (zeroSection (Model 2) (ActualNormalQuotient G) p) =
      zeroSection (Model 2) (ActualNormalQuotient G) p := by
    simp only [normalScale, zeroSection, smul_zero]
  rw [hs]

/-- Every intermediate point stays in the SAME closed normal tube. -/
theorem actualTubeDeformation_mem_closedImage (r : ℝ) (hr : r ≤ actualUniformNormalRadius G)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Ambient d)
    (hx : x ∈ actualNormalClosedDiskImage G r) :
    actualTubeDeformation G t x ∈ actualNormalClosedDiskImage G r :=
  ⟨normalScale G t ((actualRelativeNormalHomeomorph G).symm x),
    normalScale_mem_closedDisk G r t ht _ (actualInverse_mem_closedDisk G r hr x hx), rfl⟩

/-- The base point is fixed throughout the actual deformation. -/
theorem actualTubeRetraction_deformation (r : ℝ) (hr : r ≤ actualUniformNormalRadius G)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Ambient d)
    (hx : x ∈ actualNormalClosedDiskImage G r) :
    actualTubeRetraction G (actualTubeDeformation G t x) = actualTubeRetraction G x := by
  unfold actualTubeRetraction actualTubeDeformation
  rw [(actualRelativeNormalHomeomorph G).left_inv
    (normalScale_mem_actualSource G r hr t ht _ (actualInverse_mem_closedDisk G r hr x hx))]
  rfl

/-- Joint smoothness on every actual uniform-radius closed tube, including
the axis and both parameter endpoints.  The source containment is derived. -/
theorem actualTubeDeformation_contMDiffOn (r : ℝ)
    (hr : r ≤ actualUniformNormalRadius G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓡 4)) (𝓡 4) ∞
      (fun z : ℝ × Ambient d => actualTubeDeformation G z.1 z.2)
      (Icc (0 : ℝ) 1 ×ˢ actualNormalClosedDiskImage G r) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hinv := (actualRelativeNormalHomeomorph_properties G).2.2.2.2.2.1
  have hreal := (actualRelativeNormalHomeomorph_properties G).2.2.2.2.1
  have hp : ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓡 4)) (𝓘(ℝ,ℝ).prod IN) ∞
      (fun z : ℝ × Ambient d => (z.1, (actualRelativeNormalHomeomorph G).symm z.2))
      (Icc (0 : ℝ) 1 ×ˢ actualNormalClosedDiskImage G r) := by
    apply contMDiffOn_fst.prodMk
    exact hinv.comp contMDiffOn_snd (fun z hz => closedDiskImage_subset_actualTarget G r hr hz.2)
  have hscale := (normalScale_contMDiff G).contMDiffOn (s := Set.univ) |>.comp hp (fun _ _ => mem_univ _)
  exact hreal.comp hscale (fun z hz => normalScale_mem_actualSource G r hr z.1 hz.1 _
    (actualInverse_mem_closedDisk G r hr z.2 hz.2))

#print axioms actualRelativeNormalRadius_scale
#print axioms normalScale_contMDiff
#print axioms normalScale_mem_actualSource
#print axioms actualTubeDeformation_zero
#print axioms actualTubeDeformation_one
#print axioms actualTubeRetraction_surface
#print axioms actualTubeDeformation_surface
#print axioms actualTubeDeformation_mem_closedImage
#print axioms actualTubeRetraction_deformation
#print axioms actualTubeDeformation_contMDiffOn
end KnotHolonomy.ContractRevision20261029.ActualNormalTubeRadialDeformation
end
