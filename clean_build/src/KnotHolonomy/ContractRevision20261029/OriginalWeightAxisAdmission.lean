import KnotHolonomy.ContractRevision20261029.OriginalWeightAxisFactor

/-!
Global separation of the literal original and positive-axis weight admissions.
Starting with ANY originally admitted weight on the SAME geometry and atlas,
an actual globally admitted weight with the SAME delta and exact t>1 tails is
constructed that has no strictly positive full-axis lift. The construction is
supported at time<1. This does not yet exhibit a nonlinear solution/core whose
native output fails L2, and is not a counterexample to full 03.06.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.OriginalWeightAxisAdmission
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness
open KnotHolonomy.ContractRevision20261029.OriginalWeightAxisFactor
open KnotHolonomy.ContractRevision20261021.OrbifoldScalarBumps
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)

theorem originalOrbifoldScalar_mul {phi psi : ASDGeometry.Complement G → ℝ}
    (hphi : ASDDomains.OrbifoldScalar E atlas phi)
    (hpsi : ASDDomains.OrbifoldScalar E atlas psi) :
    ASDDomains.OrbifoldScalar E atlas (fun q => phi q * psi q) := by
  intro s
  obtain ⟨f,hf,hmf,hdf⟩ := hphi s
  obtain ⟨g,hg,hmg,hdg⟩ := hpsi s
  refine ⟨fun z => f z * g z,hf.mul hg,?_,?_⟩
  · intro z
    exact congrArg₂ (fun a b : ℝ => a * b) (hmf z) (hmg z)
  · intro k z hz
    exact congrArg₂ (fun a b : ℝ => a * b) (hdf k z hz) (hdg k z hz)

theorem originalEndRescaling_mul_factor
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (hphi : ASDDomains.OriginalEndRescalingCondition E atlas reducible delta phi)
    (f : Completion.Ambient d → ℝ)
    (hf : letI := G.ambientCharts; letI := G.ambientManifold
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f)
    (horb : ASDDomains.OrbifoldScalar E atlas (fun q => f q.val))
    (hbounds : ∀ q : ASDGeometry.Complement G, 0 < f q.val ∧ f q.val ≤ 1)
    (htail : ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      f (ASDGeometry.openEndMap (d := d) side p) = 1) :
    ASDDomains.OriginalEndRescalingCondition E atlas reducible delta (fun q => phi q * f q.val) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  refine ⟨⟨hphi.1.1.mul (hf.comp (contMDiff_subtype_val (U := G.complementOpen))),
    ?_,hphi.1.2.2.1,?_⟩,originalOrbifoldScalar_mul E atlas hphi.2 horb⟩
  · intro q
    refine ⟨mul_pos (hphi.1.2.1 q).1 (hbounds q).1,?_⟩
    calc
      phi q * f q.val ≤ 1 * f q.val :=
        mul_le_mul_of_nonneg_right (hphi.1.2.1 q).2 (hbounds q).1.le
      _ ≤ 1 := by simpa only [one_mul] using (hbounds q).2
  · intro side p ht hp
    change phi (ASDGeometry.endPoint G side p hp) * f (ASDGeometry.openEndMap side p) = _
    rw [htail side p ht,mul_one]
    exact hphi.1.2.2.2 side p ht hp

/-- Strictly positive alternative lifts cannot conceal the zero on the axis:
the original off-axis source is dense, so every continuous extension agrees. -/
theorem factor_zero_excludes_positive_lift
    {phi : ASDGeometry.Complement G → ℝ}
    (hphi : ASDDomains.OrbifoldScalar E atlas phi)
    (t : Completion.Surface d) (f : Completion.Ambient d → ℝ)
    (hf : Continuous f) (hzero : f (Completion.surfaceMap d t) = 0) :
    ¬ KnotHolonomy.ContractRevision20261020.ASDDomains.PositiveOrbifoldScalar
      E atlas (fun q => phi q * f q.val) := by
  intro hp
  obtain ⟨F,hF,hFm,hFd⟩ := hphi t
  obtain ⟨P,hP,hPm,hPd,hPpos⟩ := hp t
  let C := (atlas.charts t).chart
  let c := C.chart.symm (Completion.surfaceMap d t)
  have hc : c ∈ ASDGeometry.uniformizingSource G nu C :=
    actualSurfaceCoordinates_mem_uniformizingSource G nu C t (atlas.covers_surface t)
  have hmap : ContinuousOn (ASDGeometry.uniformizingMap G nu C)
      (ASDGeometry.uniformizingSource G nu C) :=
    fun z hz => (actualUniformizingMap_continuousAt G nu C hz).continuousWithinAt
  have hmul : ContinuousOn (fun z => F z * f (ASDGeometry.uniformizingMap G nu C z))
      (ASDGeometry.uniformizingSource G nu C) :=
    hF.continuousOn.mul (hf.comp_continuousOn' hmap)
  have he : EqOn P (fun z => F z * f (ASDGeometry.uniformizingMap G nu C z))
      (ASDAdjoint.OffAxisSource (G := G) nu C) := by
    intro z hz
    change P z = F z * f (ASDGeometry.uniformizingMap G nu C z)
    simpa only [hFm ⟨z,hz⟩,ASDAdjoint.coverPoint,C] using hPm ⟨z,hz⟩
  have hall := actualContinuousExtension_unique G nu C P _ hP.continuousOn hmul he
  have hbase : ASDGeometry.uniformizingMap G nu C c = Completion.surfaceMap d t := by
    change C.chart (ASDGeometry.normalUniformizingCoordinates nu c) = _
    rw [normalUniformizingCoordinates_eq_self_of_axis nu c
      (actualSurfaceChartCenter_axis E atlas t)]
    exact C.chart.right_inv (atlas.covers_surface t)
  have hz : P c = 0 := by
    calc
      P c = F c * f (ASDGeometry.uniformizingMap G nu C c) := hall hc
      _ = 0 := by rw [hbase,hzero,mul_zero]
  exact (ne_of_gt (hPpos c hc)) hz

/-- The exact original tails are unchanged, with no epsilon/rate/atlas change.
The zero-axis scalar is produced globally on the same completed manifold. -/
theorem original_admission_exists_not_regular
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (hphi : ASDDomains.OriginalEndRescalingCondition E atlas reducible delta phi) :
    ∃ psi : ASDGeometry.Complement G → ℝ,
      ASDDomains.OriginalEndRescalingCondition E atlas reducible delta psi ∧
      ¬ KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
        E atlas reducible delta psi := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let p : Circle × Completion.PositiveTime := (1,⟨1/4,by change (0:ℝ) < 1/4; norm_num⟩)
  let t := actualOpenSurfaceEnd d false p
  let U : Set (Completion.Ambient d) := {q | actualAttachedTime d q < 1}
  have hU : IsOpen U := isOpen_lt (actualAttachedTime_continuous d) continuous_const
  have ht : Completion.surfaceMap d t ∈ U := by
    change actualAttachedTime d (Completion.surfaceMap d (actualOpenSurfaceEnd d false p)) < 1
    rw [actualAttachedTime_openSurfaceEnd]
    norm_num [p]
  obtain ⟨f,hf,horb,hbounds,hzero,houtside⟩ := exists_globalAxisFactor E atlas t U hU ht
  refine ⟨fun q => phi q * f q.val,
    originalEndRescaling_mul_factor E atlas hphi f hf horb hbounds ?_,?_⟩
  · intro side q hq
    apply houtside
    change ¬ actualAttachedTime d (ASDGeometry.openEndMap side q) < 1
    rw [actualAttachedTime_openEnd_all]
    exact not_lt_of_ge hq.le
  · intro hregular
    exact factor_zero_excludes_positive_lift E atlas hphi.2 t f hf.continuous hzero hregular.2

#print axioms originalOrbifoldScalar_mul
#print axioms originalEndRescaling_mul_factor
#print axioms factor_zero_excludes_positive_lift
#print axioms original_admission_exists_not_regular
end KnotHolonomy.ContractRevision20261029.OriginalWeightAxisAdmission
