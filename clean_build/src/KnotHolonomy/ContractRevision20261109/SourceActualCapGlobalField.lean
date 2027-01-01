import KnotHolonomy.ContractRevision20261109.SourceActualCapCollarField

/-!
Generate one actual smooth ambient field on an open neighborhood of the
whole unit sphere.  Its radial-definer speed is exactly one and it is tangent
to the unchanged SOURCE cap wherever the cap meets that neighborhood.
The partition is generated from the actual finite boundary cover.  Its sum
is normalized on its positive open set; equality one only on the sphere is
not incorrectly promoted to equality one on a neighborhood.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapGlobalField
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry SurfaceBoundaryDefiningFunction
open SeifertRadialPushIn (ballDefiner ballDefiner_contDiff)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts SourceActualCapCollarField

theorem ballDefiner_derivative (y v : E4) :
    fderiv ℝ ballDefiner y v = -2 * ⟪y,v⟫_ℝ := by
  have hd := (hasFDerivAt_const (1 : ℝ) y).sub
    ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y))
  change (fderiv ℝ ((fun _ : E4 => (1 : ℝ)) - fun t : E4 => ⟪id t,id t⟫_ℝ) y) v = _
  rw [hd.fderiv]
  simp only [sub_apply,zero_apply,id_eq,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply,
    fderivInnerCLM_apply]
  rw [real_inner_comm v y]
  ring

def sphereRadialInwardField (y : E4) : E4 := -(2 * ⟪y,y⟫_ℝ)⁻¹ • y

theorem sphereRadialInwardField_contDiffAt (y : E4) (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ sphereRadialInwardField y := by
  have hn : (2 : ℝ)*⟪y,y⟫_ℝ ≠ 0 := mul_ne_zero (by norm_num) (inner_self_ne_zero.mpr hy)
  exact (((contDiffAt_const.mul (contDiffAt_id.inner ℝ contDiffAt_id)).inv hn).neg).smul
    contDiffAt_id

theorem sphereRadialInwardField_definer_speed (y : E4) (hy : y ≠ 0) :
    fderiv ℝ ballDefiner y (sphereRadialInwardField y) = 1 := by
  rw [ballDefiner_derivative,sphereRadialInwardField,real_inner_smul_right]
  have hn : ⟪y,y⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hy
  field_simp

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- All geometric suppliers are generated from the same original cap. -/
theorem exists_actualCapPartitionField :
    ∃ (W : E4 → ℝ) (G : E4 → E4), ContDiff ℝ ∞ W ∧ ContDiff ℝ ∞ G ∧
      (∀ y ∈ Metric.sphere (0 : E4) 1, W y = 1) ∧
      (∀ y, fderiv ℝ ballDefiner y (G y) = W y) ∧
      (∀ p : CapSurface x,
        G ((sourceCap x d).map p) ∈ (mvfderiv boundaryModel (sourceCap x d).map p).range) := by
  classical
  obtain ⟨ps,hps⟩ := capLocalCollarWindow_finite_boundary_cover x d
  let I := Option {p : CapSurface x // p ∈ ps}
  let patches : I → Set E4
    | none => (sourceCapDivisor x d)ᶜ ∩ {y | y ≠ 0}
    | some p => capLocalCollarWindow x d p.val
  let fields : I → E4 → E4
    | none => sphereRadialInwardField
    | some p => capLocalCollarField x d p.val
  have hOpen (i : I) : IsOpen (patches i) := by
    cases i with
    | none =>
      exact (sourceCapDivisor_closed x d).isOpen_compl.inter
        (isOpen_ne_fun continuous_id continuous_const)
    | some p => exact capLocalCollarWindow_isOpen x d p.val
  have hCover : Metric.sphere (0 : E4) 1 ⊆ ⋃ i, patches i := by
    intro y hy
    by_cases hcap : y ∈ sourceCapDivisor x d
    · obtain ⟨p,hp⟩ := mem_iUnion.mp (hps ⟨hcap,hy⟩)
      obtain ⟨hp,hyU⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨some ⟨p,hp⟩,hyU⟩
    · refine mem_iUnion.mpr ⟨none,hcap,?_⟩
      intro hzero
      simpa [hzero] using hy
  have hSmooth (i : I) (y : E4) (hy : y ∈ patches i) :
      ContDiffAt ℝ ∞ (fields i) y := by
    cases i with
    | none => exact sphereRadialInwardField_contDiffAt y hy.2
    | some p => exact capLocalCollarField_contDiffAt x d p.val y hy
  have hSpeed (i : I) (y : E4) (hy : y ∈ patches i) :
      fderiv ℝ ballDefiner y (fields i y) = 1 := by
    cases i with
    | none => exact sphereRadialInwardField_definer_speed y hy.2
    | some p => exact capLocalCollarField_definer_speed x d p.val y hy
  have hTangent (i : I) (p : CapSurface x) (hp : (sourceCap x d).map p ∈ patches i) :
      fields i ((sourceCap x d).map p) ∈
        (mvfderiv boundaryModel (sourceCap x d).map p).range := by
    cases i with
    | none => exact False.elim (hp.1 (mem_range_self p))
    | some q => exact capLocalCollarField_tangent x d q.val p hp
  obtain ⟨w,hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E4)
    Metric.isClosed_sphere patches hOpen hCover
  let totalWeight : E4 → ℝ := fun y => ∑ i : I, w i y
  let totalField : E4 → E4 := fun y => ∑ i : I, w i y • fields i y
  have hwSmooth : ContDiff ℝ ∞ totalWeight :=
    ContDiff.sum (fun i _ => (w i).contMDiff.contDiff)
  have hFieldSmooth : ContDiff ℝ ∞ totalField := by
    apply ContDiff.sum
    intro i _
    exact (w.contMDiff_smul (n := ⊤) (i := i)
      (fun y hy => (hSmooth i y (hw i hy)).contMDiffAt)).contDiff
  have hSphere (y : E4) (hy : y ∈ Metric.sphere (0 : E4) 1) : totalWeight y = 1 := by
    simpa only [totalWeight,finsum_eq_sum_of_fintype] using w.sum_eq_one hy
  have hFieldSpeed (y : E4) : fderiv ℝ ballDefiner y (totalField y) = totalWeight y := by
    dsimp only [totalField]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz : w i y = 0
    · simp [hz]
    · have hy : y ∈ patches i := hw i (subset_closure hz)
      rw [map_smul,hSpeed i y hy,smul_eq_mul,mul_one]
  have hFieldTangent (p : CapSurface x) : totalField ((sourceCap x d).map p) ∈
      (mvfderiv boundaryModel (sourceCap x d).map p).range := by
    apply Submodule.sum_mem
    intro i _
    by_cases hz : w i ((sourceCap x d).map p) = 0
    · simp [hz]
    · apply Submodule.smul_mem
      exact hTangent i p (hw i (subset_closure hz))
  exact ⟨totalWeight,totalField,hwSmooth,hFieldSmooth,hSphere,hFieldSpeed,hFieldTangent⟩

/-- A common open neighborhood of the whole sphere, with exact speed one. -/
theorem exists_actualCapAmbientCollarField :
    ∃ (U : Set E4) (X : E4 → E4), IsOpen U ∧ Metric.sphere (0 : E4) 1 ⊆ U ∧
      ContDiffOn ℝ ∞ X U ∧
      (∀ y ∈ U, fderiv ℝ ballDefiner y (X y) = 1) ∧
      (∀ p : CapSurface x, (sourceCap x d).map p ∈ U →
        X ((sourceCap x d).map p) ∈ (mvfderiv boundaryModel (sourceCap x d).map p).range) := by
  obtain ⟨totalWeight,totalField,hwSmooth,hFieldSmooth,hSphere,hFieldSpeed,hFieldTangent⟩ :=
    exists_actualCapPartitionField x d
  let U : Set E4 := {y | 0 < totalWeight y}
  let X : E4 → E4 := fun y => (totalWeight y)⁻¹ • totalField y
  refine ⟨U,X,isOpen_lt continuous_const hwSmooth.continuous,?_,?_,?_,?_⟩
  · intro y hy
    change 0 < totalWeight y
    rw [hSphere y hy]
    norm_num
  · intro y hy
    exact ((hwSmooth.contDiffAt.inv hy.ne').smul hFieldSmooth.contDiffAt).contDiffWithinAt
  · intro y hy
    change fderiv ℝ ballDefiner y ((totalWeight y)⁻¹ • totalField y) = 1
    rw [map_smul,hFieldSpeed,smul_eq_mul,inv_mul_cancel₀ hy.ne']
  · intro p _
    exact Submodule.smul_mem _ _ (hFieldTangent p)

#print axioms ballDefiner_derivative
#print axioms exists_actualCapPartitionField
#print axioms exists_actualCapAmbientCollarField
end KnotHolonomy.ContractRevision20261109.SourceActualCapGlobalField
