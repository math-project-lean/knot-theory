import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08IncomingPlaneParameter
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Manifold ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open PD05 GC11
local notation "V" => Model 2
local notation "I2" => 𝓡 2
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold I2 ∞ Y] [T2Space Y]

/-- The actual parameter derivative in the recalibrated physical point chart
is positive whenever the native ordered frame evaluates positively.
Uses only derivatives at the given point; no global chart assumption. -/
theorem ct08_param_positive_in_physical_point_chart
    (O : SmoothOrientation (n:=2) Y) (f : V → Y) (z : V)
    (df : ContMDiffAt I2 I2 ∞ f z)
    (hp : 0 < nativeOrientationParameterCoefficient O f z) :
    DifferentiableAt ℝ ((surfacePointChart O (f z)) ∘ f) z ∧
    0 < (fderiv ℝ ((surfacePointChart O (f z)) ∘ f) z).det := by
  let p := f z
  let R := surfacePointCorrection O p
  let e := chartAt V p
  have hz : p ∈ (extChartAt I2 p).source := by
    rw [extChartAt_source]
    exact mem_chart_source V p
  have h := surfaceParam_clock O p f z (df.mdifferentiableAt (by simp)) hz
  have de : DifferentiableAt ℝ (e ∘ f) z := by
    have m := (contMDiffOn_chart (I:=I2) (n:=∞) (x:=p)).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source V p))
    exact (contMDiffAt_iff_contDiffAt.mp (m.comp z df)).differentiableAt (by simp)
  have e' : (extChartAt I2 p) ∘ f = e ∘ f := rfl
  rw [e'] at h
  change DifferentiableAt ℝ (R.toContinuousLinearMap ∘ (e ∘ f)) z ∧
    0 < (fderiv ℝ (R.toContinuousLinearMap ∘ (e ∘ f)) z).det
  have dr := R.toContinuousLinearMap.hasFDerivAt (x:= e (f z))
  refine ⟨(dr.comp z de.hasFDerivAt).differentiableAt,?_⟩
  rw [(dr.comp z de.hasFDerivAt).fderiv]
  change 0 < LinearMap.det (R.toContinuousLinearMap.toLinearMap.comp
    (fderiv ℝ (e ∘ f) z).toLinearMap)
  rw [LinearMap.det_comp]
  let A := physicalSurfaceChartCoefficient O p p
  let D := (fderiv ℝ (e ∘ f) z).det
  let B := R.toContinuousLinearMap.det
  have a : 0 < A*D := h ▸ hp
  have b : 0 < B*A := surfacePointCorrection_pos O p
  change 0 < B*D
  have q := mul_pos b a
  rw [show (B*A)*(A*D) = (B*D)*A^2 by ring] at q
  exact pos_of_mul_pos_left q (sq_nonneg A)

#print axioms ct08_param_positive_in_physical_point_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GP01 Geometry.GP02 Geometry.GG01.IncomingSign PD06 GC11
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "I2" => 𝓡 2
local notation "Ih" => modelWithCornersEuclideanHalfSpace 2
local notation "A" => SurfaceAngleTimeModel
local notation "Y" => OriginalSigma x d G

def ct08ParamCorePoint : PuncturedSource d.disk :=
  originalNegativeSurfaceCollar d.disk (ct08ActualIncomingPolarSeed x d)
def ct08ActualOriginalPlaneParam : E2 → PuncturedSource d.disk :=
  originalNegativeSurfaceCollar d.disk ∘ ct08PolarPlaneParameter x d

theorem ct08_actual_original_plane_param_value :
    ct08ActualOriginalPlaneParam x d (ct08PolarPlaneCenter x d) = ct08ParamCorePoint x d := by
  unfold ct08ActualOriginalPlaneParam ct08ParamCorePoint
  change originalNegativeSurfaceCollar d.disk (ct08PolarPlaneParameter x d (ct08PolarPlaneCenter x d)) = _
  rw [ct08_polar_plane_parameter_center]

theorem ct08_actual_original_plane_param_smooth :
    ContMDiffAt I2 Ih ∞ (ct08ActualOriginalPlaneParam x d) (ct08PolarPlaneCenter x d) :=
  ((originalNegativeSurfaceCollar_smooth d.disk) _).comp _ (ct08_polar_plane_parameter_smooth x d)

theorem ct08_actual_original_plane_param_positive_frame :
    PositiveSourceFrame d.disk (ct08ActualOriginalPlaneParam x d (ct08PolarPlaneCenter x d))
      (fun i => mfderiv I2 Ih (ct08ActualOriginalPlaneParam x d) (ct08PolarPlaneCenter x d)
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  let C := ct08PolarPlaneCenter x d
  let J := ct08PolarPlaneParameter x d
  let g := originalNegativeSurfaceCollar d.disk
  have h := mfderiv_comp C ((originalNegativeSurfaceCollar_smooth d.disk (J C)).mdifferentiableAt (by simp))
    ((ct08_polar_plane_parameter_smooth x d).mdifferentiableAt (by simp))
  have e : (fun i => mfderiv I2 Ih (g ∘ J) C (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      (fun i => mfderiv A Ih g (J C) (originalSurfaceTimeAngularFrame i)) := by
    funext i
    let v := EuclideanSpace.basisFun (Fin 2) ℝ i
    have h1 := congrArg (fun L : E2 →L[ℝ] E2 => L v) h
    change mfderiv I2 Ih (g ∘ J) C v = mfderiv A Ih g (J C) (mfderiv I2 A J C v) at h1
    exact h1.trans (congrArg (mfderiv A Ih g (J C))
      (ct08_polar_plane_parameter_derivative_frame x d i))
  change PositiveSourceFrame d.disk (g (J C))
    (fun i => mfderiv I2 Ih (g ∘ J) C (EuclideanSpace.basisFun (Fin 2) ℝ i))
  rw [e]
  exact originalNegativeSurfaceCollar_positive_frame d.disk (J C)

/-- The actual source ambient positive Jacobian uses precisely the ordered
basis that calibrates the retained physical top form. -/
theorem ct08_actual_original_plane_param_ambient_det :
    let F := (Subtype.val : PuncturedSource d.disk → E2) ∘ ct08ActualOriginalPlaneParam x d
    ContDiffAt ℝ ∞ F (ct08PolarPlaneCenter x d) ∧
      0 < (fderiv ℝ F (ct08PolarPlaneCenter x d)).det := by
  dsimp only
  let f := ct08ActualOriginalPlaneParam x d
  let p := ct08PolarPlaneCenter x d
  let v : PuncturedSource d.disk → E2 := Subtype.val
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have ds := (ct08_actual_original_plane_param_smooth x d).mdifferentiableAt (by simp)
  have dv := (((puncturedSource_inclusion_smooth d.disk) (f p)).mdifferentiableAt (by simp))
  have smooth := ((puncturedSource_inclusion_smooth d.disk) (f p)).comp p
    (ct08_actual_original_plane_param_smooth x d)
  refine ⟨contMDiffAt_iff_contDiffAt.mp smooth,?_⟩
  have pos := ct08_actual_original_plane_param_positive_frame x d
  change 0 < b.det (fun i => mfderiv Ih I2 v (f p) (mfderiv I2 Ih f p (b i))) at pos
  have eq := mfderiv_comp p dv ds
  rw [mfderiv_eq_fderiv] at eq
  let L := fderiv ℝ (v ∘ f) p
  have e : (fun i => mfderiv Ih I2 v (f p) (mfderiv I2 Ih f p (b i))) =
      L.toLinearMap ∘ b := by
    funext i
    exact congrArg (fun q : E2 →L[ℝ] E2 => q (b i)) eq.symm
  rw [e,Module.Basis.det_comp,Module.Basis.det_self,mul_one] at pos
  exact pos

theorem ct08_actual_original_scaled_plane_param_ambient_det (r : ℝ) (hr : 0 < r) :
    let F := (sourceChartScale (ct08ParamCorePoint x d) r) ∘ ct08ActualOriginalPlaneParam x d
    ContDiffAt ℝ ∞ F (ct08PolarPlaneCenter x d) ∧
      0 < (fderiv ℝ F (ct08PolarPlaneCenter x d)).det := by
  dsimp only
  let Jambient := (Subtype.val : PuncturedSource d.disk → E2) ∘ ct08ActualOriginalPlaneParam x d
  let p := ct08PolarPlaneCenter x d
  let a := (ct08ParamCorePoint x d).val
  let L : E2 →L[ℝ] E2 := r⁻¹ • ContinuousLinearMap.id ℝ E2
  have h := ct08_actual_original_plane_param_ambient_det x d
  change ContDiffAt ℝ ∞ Jambient p ∧ 0 < (fderiv ℝ Jambient p).det at h
  have se : ContDiffAt ℝ ∞ (fun y : E2 => r⁻¹ • (y - a)) (Jambient p) :=
    (contDiff_id.sub contDiff_const).contDiffAt.const_smul _
  have baseDer : HasFDerivAt (fun y : E2 => y-a) (ContinuousLinearMap.id ℝ E2) (Jambient p) :=
    (hasFDerivAt_id (Jambient p)).sub_const a
  have der : HasFDerivAt (fun y : E2 => r⁻¹ • (y - a)) L (Jambient p) := by
    have q := baseDer.const_smul (r⁻¹)
    change HasFDerivAt (fun y : E2 => r⁻¹ • (y-a)) L (Jambient p) at q
    exact q
  change ContDiffAt ℝ ∞ ((fun y : E2 => r⁻¹ • (y-a)) ∘ Jambient) p ∧ _
  refine ⟨se.comp p h.1,?_⟩
  change 0 < (fderiv ℝ ((fun y : E2 => r⁻¹ • (y-a)) ∘ Jambient) p).det
  rw [(der.comp p (h.1.differentiableAt (by simp)).hasFDerivAt).fderiv]
  change 0 < LinearMap.det (L.toLinearMap.comp (fderiv ℝ Jambient p).toLinearMap)
  rw [LinearMap.det_comp]
  have eq : L.toLinearMap = r⁻¹ • (LinearMap.id : E2 →ₗ[ℝ] E2) := rfl
  have dim : Module.finrank ℝ E2 = 2 := by simp [E2]
  rw [eq,LinearMap.det_smul,LinearMap.det_id,dim,mul_one]
  exact mul_pos (pow_pos (inv_pos.mpr hr) 2) h.2

/-- The same native parameter gives the positive physical Σ reading with
the frozen original orientation, before passage to any point homology. -/
theorem ct08_actual_original_plane_param_sigma_positive
    (P : GP01Data x d G) :
    letI := originalSigmaChartedSpace x d G
    ∀ O : SmoothOrientation (n:=2) Y,
      (∀ q w,0 < O.topForm q w ↔ actualSigmaRay x d G P q w) →
      let f := (actual_CT08_whole_original_source_to_Sigma x d G) ∘ ct08ActualOriginalPlaneParam x d
      ContMDiffAt I2 I2 ∞ f (ct08PolarPlaneCenter x d) ∧
      0 < nativeOrientationParameterCoefficient O f (ct08PolarPlaneCenter x d) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := originalSigmaChartedSpace x d G
  letI := originalSigmaIsManifold x d G P
  intro O orient
  let C := ct08PolarPlaneCenter x d
  let K := ct08ActualOriginalPlaneParam x d
  let p := K C
  let L := ct08OriginalCoreLift x d G
  let f := retainedInDivisor x d G
  let j : originalSurfacePortion x d G → Surface d.disk := Subtype.val
  have dK := (ct08_actual_original_plane_param_smooth x d).mdifferentiableAt (by simp)
  have hL : ContMDiff Ih I2 ∞ L := (ContMDiff.subtypeVal_comp_iff _ _).mp G.surfaceCore_smooth
  have dL := (hL p).mdifferentiableAt (by simp)
  have df := ((retainedInSigma_smooth x d G P) (L p)).mdifferentiableAt (by simp)
  have dj := ((contMDiff_subtype_val (I:=I2) (n:=∞) (L p)).mdifferentiableAt (by simp))
  have l := mfderiv_comp p dj dL
  change mfderiv Ih I2 (surfaceCore d.disk) p =
    (mfderiv I2 I2 j (L p)).comp (mfderiv Ih I2 L p) at l
  rw [GC01.openSubtype_mfderiv_identity] at l
  have Lder (u : E2) : mfderiv Ih I2 L p u = mfderiv Ih I2 (surfaceCore d.disk) p u :=
    (congrArg (fun R : E2 →L[ℝ] E2 => R u) l).symm
  change ContMDiffAt I2 I2 ∞ (f ∘ L ∘ K) C ∧ _
  refine ⟨((retainedInSigma_smooth x d G P) (L p)).comp C
    ((hL p).comp C (ct08_actual_original_plane_param_smooth x d)),?_⟩
  apply (orient _ _).mpr
  change actualSigmaRay x d G P (f (L p))
    (fun i => mfderiv I2 I2 (f ∘ L ∘ K) C (EuclideanSpace.basisFun (Fin 2) ℝ i))
  have h1 := mfderiv_comp C df (dL.comp C dK)
  have h2 := mfderiv_comp C dL dK
  have e : (fun i => mfderiv I2 I2 (f ∘ L ∘ K) C (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      (fun i => mfderiv I2 I2 f (L p)
        (mfderiv Ih I2 (surfaceCore d.disk) p (mfderiv I2 Ih K C (EuclideanSpace.basisFun (Fin 2) ℝ i)))) := by
    funext i
    let v := EuclideanSpace.basisFun (Fin 2) ℝ i
    have c1 := congrArg (fun R : E2 →L[ℝ] E2 => R v) h1
    have c2 := congrArg (fun R : E2 →L[ℝ] E2 => R v) h2
    change mfderiv I2 I2 (L ∘ K) C v = mfderiv Ih I2 L p (mfderiv I2 Ih K C v) at c2
    exact c1.trans (congrArg (mfderiv I2 I2 f (L p)) (c2.trans (Lder _)))
  rw [e]
  exact sigmaCT08_actual_source_positive_ray x d G P
    ⟨p,actual_CT08_whole_original_core_retained x d G p⟩ _
    (ct08_actual_original_plane_param_positive_frame x d)

#print axioms ct08_actual_original_plane_param_value
#print axioms ct08_actual_original_plane_param_positive_frame
#print axioms ct08_actual_original_plane_param_ambient_det
#print axioms ct08_actual_original_scaled_plane_param_ambient_det
#print axioms ct08_actual_original_plane_param_sigma_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
