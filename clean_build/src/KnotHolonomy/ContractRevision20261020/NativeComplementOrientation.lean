import KnotHolonomy.ContractRevision20261020.NativeHodgeArbitraryBasis
import KnotHolonomy.ContractRevision20261020.PositiveWeightComplementDifferential

/-! Smoothness and nonvanishing of the SAME ambient orientation pulled
back by the literal open-complement inclusion. The chart comparison uses
the actual inverse charts and their actual manifold derivatives. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeMetricCoordinates PositiveWeightSupply

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

theorem nativeComplementOrientation_nonvanishing (q : ASDGeometry.Complement G) :
    ASDGeometry.orientationForm G q ≠ 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  obtain ⟨e,he⟩ := actualComplement_inclusion_isInvertible G q
  intro hz
  apply G.ambientOrientation.nonvanishing q.val
  apply ContinuousAlternatingMap.ext
  intro v
  change (G.ambientOrientation.topForm q.val) v = 0
  have hv := congrArg (fun A => A (fun i => e.symm (v i))) hz
  change (G.ambientOrientation.topForm q.val)
    (fun i => mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q
        (e.symm (v i))) = 0 at hv
  rw [← he] at hv
  simpa only [ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using hv

theorem nativeComplementChart_target_subset (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    (extChartAt (𝓡 4) a).target ⊆ (extChartAt (𝓡 4) a.val).target := by
  letI := G.ambientCharts
  simp only [extChartAt_target,modelWithCornersSelf_coe_symm,
    modelWithCornersSelf_coe,preimage_id,range_id,inter_univ]
  exact (chartAt (Model 4) a.val).subtypeRestr_target_subset (s := G.complementOpen) ⟨a⟩

theorem nativeComplementChart_inverse_inclusion (a : ASDGeometry.Complement G)
    (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) a).target) :
    letI := G.ambientCharts
    ((extChartAt (𝓡 4) a).symm z).val = (extChartAt (𝓡 4) a.val).symm z := by
  letI := G.ambientCharts
  have ht : z ∈ ((chartAt (Model 4) a.val).subtypeRestr
      (s := G.complementOpen) ⟨a⟩).target := by
    change z ∈ (chartAt (Model 4) a).target
    simpa only [extChartAt_target,modelWithCornersSelf_coe_symm,
      modelWithCornersSelf_coe,preimage_id,range_id,inter_univ] using hz
  exact (chartAt (Model 4) a.val).subtypeRestr_symm_apply ⟨a⟩ ht

/-- The exact inclusion derivative sends the actual complement chart
frame to the actual ambient chart frame at the identical coordinate. -/
theorem nativeComplementChartFrame_inclusion (a : ASDGeometry.Complement G)
    (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) a).target) (i : Fin 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)
      ((extChartAt (𝓡 4) a).symm z) (chartFrame a z i) = chartFrame a.val z i := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let f := (extChartAt (𝓡 4) a).symm
  have hfs : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ f z :=
    (contMDiffOn_extChartAt_symm (n := ∞) a z hz).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz)
  have hf : MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4) f z := hfs.mdifferentiableAt (by simp)
  have hi := (actualComplement_inclusion_contMDiff G (f z)).mdifferentiableAt (by simp)
  have heq : (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) ∘ f
      =ᶠ[𝓝 z] (extChartAt (𝓡 4) a.val).symm := by
    filter_upwards [(isOpen_extChartAt_target a).mem_nhds hz] with w hw
    exact nativeComplementChart_inverse_inclusion G a w hw
  have hd := heq.mfderiv_eq (I := 𝓘(ℝ,Model 4)) (I' := 𝓡 4)
  rw [mfderiv_comp z hi hf] at hd
  have hv := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm
    (EuclideanSpace.basisFun (Fin 4) ℝ i))) hd
  change mfderiv (𝓡 4) (𝓡 4)
    (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) (f z)
      (chartFrame a z i) = chartFrame a.val z i at hv
  exact hv

def nativeComplementOrientationCoefficient (a : ASDGeometry.Complement G) (z : Model 4) : ℝ :=
  ASDGeometry.orientationForm G ((extChartAt (𝓡 4) a).symm z) (chartFrame a z)

theorem nativeComplementOrientationCoefficient_eq_ambient
    (a : ASDGeometry.Complement G) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) a).target) :
    letI := G.ambientCharts
    nativeComplementOrientationCoefficient G a z =
      G.ambientOrientation.topForm ((extChartAt (𝓡 4) a.val).symm z)
        (chartFrame a.val z) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  change (G.ambientOrientation.topForm ((extChartAt (𝓡 4) a).symm z).val)
    (fun i => mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)
      ((extChartAt (𝓡 4) a).symm z) (chartFrame a z i)) = _
  simp_rw [nativeComplementChartFrame_inclusion G a z hz]
  rw [nativeComplementChart_inverse_inclusion G a z hz]

theorem nativeComplementOrientationCoefficient_contDiffOn (a : ASDGeometry.Complement G) :
    ContDiffOn ℝ ∞ (nativeComplementOrientationCoefficient G a)
      (extChartAt (𝓡 4) a).target := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact ((G.ambientOrientation.coefficients_smooth a.val).mono
    (nativeComplementChart_target_subset G a)).congr
      (fun z hz => nativeComplementOrientationCoefficient_eq_ambient G a z hz)

theorem nativeComplementOrientationCoefficient_ne_zero (a : ASDGeometry.Complement G)
    (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) a).target) :
    nativeComplementOrientationCoefficient G a z ≠ 0 := by
  have h := nativeTopForm_basis_ne_zero (actualChartTangentBasis a z hz)
    (ASDGeometry.orientationForm G ((extChartAt (𝓡 4) a).symm z))
    (nativeComplementOrientation_nonvanishing G _)
  have he : (actualChartTangentBasis a z hz : Fin 4 →
      TangentSpace (𝓡 4) ((extChartAt (𝓡 4) a).symm z)) = chartFrame a z :=
    funext (actualChartTangentBasis_apply a z hz)
  rw [he] at h
  exact h

/-- This is exactly the original orientationForm, now with both original
SmoothOrientation obligations proved on the actual complement. -/
def nativeComplementSmoothOrientation : SmoothOrientation (n := 4) (ASDGeometry.Complement G) where
  topForm := ASDGeometry.orientationForm G
  nonvanishing := nativeComplementOrientation_nonvanishing G
  coefficients_smooth := nativeComplementOrientationCoefficient_contDiffOn G

section ScalarSign
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def nativeScalarOrientationSign (t : ℝ) : ℝ := if 0 < t then 1 else -1

theorem nativeScalarOrientationSign_contDiffOn {U : Set V} (hU : IsOpen U)
    {f : V → ℝ} (hf : ContinuousOn f U) (hn : ∀ x ∈ U, f x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => nativeScalarOrientationSign (f x)) U := by
  intro x hx
  have hc := (hf x hx).continuousAt (hU.mem_nhds hx)
  by_cases hp : 0 < f x
  · have he : (fun y => nativeScalarOrientationSign (f y)) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hc.preimage_mem_nhds (Ioi_mem_nhds hp)] with y hy
      change 0 < f y at hy
      simp only [nativeScalarOrientationSign,if_pos hy]
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
  · have hm : f x < 0 := lt_of_le_of_ne (le_of_not_gt hp) (hn x hx)
    have he : (fun y => nativeScalarOrientationSign (f y)) =ᶠ[𝓝 x] fun _ => (-1 : ℝ) := by
      filter_upwards [hc.preimage_mem_nhds (Iio_mem_nhds hm)] with y hy
      change f y < 0 at hy
      simp only [nativeScalarOrientationSign,if_neg (not_lt.mpr (le_of_lt hy))]
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

end ScalarSign

theorem nativeComplementOrientationSign_contDiffOn (a : ASDGeometry.Complement G) :
    ContDiffOn ℝ ∞
      (fun z => nativeScalarOrientationSign (nativeComplementOrientationCoefficient G a z))
      (extChartAt (𝓡 4) a).target :=
  nativeScalarOrientationSign_contDiffOn (isOpen_extChartAt_target a)
    (nativeComplementOrientationCoefficient_contDiffOn G a).continuousOn
    (nativeComplementOrientationCoefficient_ne_zero G a)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
