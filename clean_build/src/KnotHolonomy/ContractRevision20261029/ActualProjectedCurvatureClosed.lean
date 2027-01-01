import KnotHolonomy.ContractRevision20261029.ActualProjectedCurvatureThomForm
import KnotHolonomy.ContractRevision20261029.ActualPhysicalLineChartPullback
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

set_option maxHeartbeats 8000000

/-!
The SAME original projected physical curvature has a genuine local primitive
and is closed. The primitive is the already constructed imaginary coefficient
of the actual normalized unit, pulled back by the actual inverse ambient chart.
Native Cartan naturality identifies its exterior derivative with the original
projected curvature tensor; mathlib's d² = 0 supplies closedness. No flatness,
fiber constancy, new curvature equation, or integrability is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261024.NativeCovariantLocalization
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomCartanOnUnion
open KnotHolonomy.ContractRevision20261029.ActualPhysicalReducedLocalCoefficient
open KnotHolonomy.ContractRevision20261029.ActualPhysicalReducedCoefficientRegularity
open KnotHolonomy.ContractRevision20261029.ActualPhysicalLineChartPullback
open KnotHolonomy.ContractRevision20261029.ActualAmbientReducedCurvatureTrace
open KnotHolonomy.ContractRevision20261029.ActualProjectedCurvatureThomForm

namespace KnotHolonomy.ContractRevision20261029.ActualProjectedCurvatureClosed

def coefficientOneForm (a : Model 4 → Model 4 →L[ℝ] ℝ) (z : Model 4) :
    Model 4 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Model 4) ℝ (0 : Fin 1) (a z)

theorem coefficientOneForm_contDiffAt
    (a : Model 4 → Model 4 →L[ℝ] ℝ) (z : Model 4) (ha : ContDiffAt ℝ ∞ a z) :
    ContDiffAt ℝ ∞ (coefficientOneForm a) z :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Model 4) (F := ℝ)
    (0 : Fin 1)).contDiff.contDiffAt.comp z ha

theorem coefficientOneForm_extDeriv_pair
    (a : Model 4 → Model 4 →L[ℝ] ℝ) (z : Model 4) (ha : ContDiffAt ℝ ∞ a z)
    (v w : Model 4) :
    extDeriv (coefficientOneForm a) z ![v,w] =
      (fderiv ℝ a z v) w - (fderiv ℝ a z w) v := by
  rw [extDeriv_apply ((coefficientOneForm_contDiffAt a z ha).differentiableAt (by simp))]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, pow_zero, one_smul,
    Fin.val_zero, Fin.val_succ, zero_add, pow_one, neg_smul, coefficientOneForm,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, Fin.removeNth, Fin.succAbove,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  change (fderiv ℝ (fun y => a y w) z) v - (fderiv ℝ (fun y => a y v) z) w = _
  simp only [fderiv_clm_apply (ha.differentiableAt (by simp)) (differentiableAt_const _),
    fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]


universe u
variable {K : Representative} {d : ImmersedDisk K}
    (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
variable (e : letI := G.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]
variable (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B) (hP : ParallelReduction E R B)

include hB hP in
private theorem physical_im_derivative
    (j : Fin 2)
    (Z : letI := G.ambientCharts; (q : Ambient d) → TangentSpace (𝓡 4) q)
    (hZ : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Z))
    (x : Ambient d) (hx : x ∈ ambientReducedFrameDomain G E R e j) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ v : TangentSpace (𝓡 4) x,
      mvfderiv (𝓡 4) (fun q => (physicalLocalCoefficient G E R e B j q (Z q)).im) x v =
        (mvfderiv (𝓡 4) (fun q => physicalLocalCoefficient G E R e B j q (Z q)) x v).im := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  have hf := (physicalLocalCoefficient_apply_smoothOn G E R e B hB hP j
    Z hZ.contMDiffOn).contMDiffAt ((ambientReducedFrameDomain_open G E R e j).mem_nhds hx)
  have hc := mvfderiv_comp (f := fun q => physicalLocalCoefficient G E R e B j q (Z q))
    (g := Complex.imCLM) x Complex.imCLM.differentiableAt.mdifferentiableAt
      (hf.mdifferentiableAt (by simp))
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hc
  exact congrArg (fun A => A v) hc

include hB hSU2 hP in
/-- The original intrinsic projected tensor is the true exterior derivative
of the SAME physical line coefficient in every actual ambient chart. -/
theorem physicalProjectedCurvature_eq_chartCartan
    (j : Fin 2) (x q : Ambient d)
    (hq : letI := G.ambientCharts; q ∈ (extChartAt (𝓡 4) x).source)
    (hu : q ∈ ambientReducedFrameDomain G E R e j) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ v w : TangentSpace (𝓡 4) q,
      actualProjectedCurvatureTwoForm G E B hB q (R.projection ⟨q,hu.1⟩) ![v,w] =
        (fderiv ℝ (physicalAmbientChartImaginary G E R e B j x)
          (extChartAt (𝓡 4) x q) (mvfderiv (𝓡 4) (extChartAt (𝓡 4) x) q v))
          (mvfderiv (𝓡 4) (extChartAt (𝓡 4) x) q w) -
        (fderiv ℝ (physicalAmbientChartImaginary G E R e B j x)
          (extChartAt (𝓡 4) x q) (mvfderiv (𝓡 4) (extChartAt (𝓡 4) x) q w))
          (mvfderiv (𝓡 4) (extChartAt (𝓡 4) x) q v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  intro v w
  obtain ⟨X,hX,hXv⟩ := exists_smooth_section_value (𝓡 4) (F := Model 4) v
  obtain ⟨Y,hY,hYw⟩ := exists_smooth_section_value (𝓡 4) (F := Model 4) w
  let phi := extChartAt (𝓡 4) x
  let c := physicalAmbientChartImaginary G E R e B j x
  have hphi : ∀ y ∈ phi.source, ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ phi y := by
    intro y hy
    exact contMDiffAt_extChartAt' (I := 𝓡 4) (x := x)
      (by simpa only [phi, extChartAt_source] using hy)
  have hc : ContDiffAt ℝ ∞ c (phi q) :=
    physicalAmbientChartImaginary_smoothAt G E R e B j hB hP x (phi q)
      (phi.map_source hq) (by rw [phi.left_inv hq]; exact hu)
  have heq (Z : (q : Ambient d) → TangentSpace (𝓡 4) q) :
      (fun y => (physicalLocalCoefficient G E R e B j y (Z y)).im) =ᶠ[𝓝 q]
        (fun y => scalarPullback (𝓡 4) c phi y (Z y)) := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓡 4) x).mem_nhds hq] with y hy
    exact (physicalAmbientChartImaginary_pullback G E R e B j x y hy (Z y)).symm
  have heqD (Z : (q : Ambient d) → TangentSpace (𝓡 4) q) :
      mvfderiv (𝓡 4) (fun y => (physicalLocalCoefficient G E R e B j y (Z y)).im) q =
        mvfderiv (𝓡 4) (fun y => scalarPullback (𝓡 4) c phi y (Z y)) q := by
    unfold mvfderiv
    rw [(heq Z).mfderiv_eq, (heq Z).self_of_nhds]
    rfl
  have htrace := congrArg Complex.im
    (physicalLocalCoefficient_cartan_eq_trace_on_neighborhood G E R e B hB hSU2 hP
      j ⟨q,hu.1⟩ hu X Y hX hY)
  simp only [Complex.sub_im] at htrace
  rw [← physical_im_derivative G E R e B hB hP j Y hY q hu (X q),
    ← physical_im_derivative G E R e B hB hP j X hX q hu (Y q), heqD Y, heqD X,
    ← physicalAmbientChartImaginary_pullback G E R e B j x q hq
      (_root_.VectorField.mlieBracket (𝓡 4) X Y q)] at htrace
  have hcartan := scalarPullback_cartan (𝓡 4) c phi phi.source
    (isOpen_extChartAt_source (I := 𝓡 4) x) hphi X Y hX hY q hq hc
  have h := htrace.symm.trans hcartan
  rw [hXv,hYw] at h
  rw [actualProjectedCurvatureTwoForm_apply_trace G E e B hB hSU2 q hu.2.1]
  exact h

/-- The actual projected curvature in the actual inverse ambient chart.
The zero extension only makes a total function; all theorems are on its
original reduced-frame domain and retain every original normal direction. -/
def physicalProjectedChartTwoForm (x : Ambient d) (z : Model 4) :
    Model 4 [⋀^Fin 2]→L[ℝ] ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  let psi := (extChartAt (𝓡 4) x).symm
  exact if h : psi z ∈ R.neighborhood then
    (actualProjectedCurvatureTwoForm G E B hB (psi z) (R.projection ⟨psi z,h⟩)).compContinuousLinearMap
      ((mfderiv 𝓘(ℝ,Model 4) (𝓡 4) psi z).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
  else 0

include hSU2 hP in
theorem physicalProjectedChartTwoForm_eq_extDeriv
    (j : Fin 2) (x : Ambient d) (z : Model 4)
    (hz : letI := G.ambientCharts; z ∈ (extChartAt (𝓡 4) x).target)
    (hu : letI := G.ambientCharts;
      (extChartAt (𝓡 4) x).symm z ∈ ambientReducedFrameDomain G E R e j) :
    physicalProjectedChartTwoForm G E R B hB x z =
      extDeriv (coefficientOneForm (physicalAmbientChartImaginary G E R e B j x)) z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  let phi := extChartAt (𝓡 4) x
  let L := (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) phi.symm z).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
  have hc := physicalAmbientChartImaginary_smoothAt G E R e B j hB hP x z hz hu
  have hchain (v : Model 4) : mvfderiv (𝓡 4) phi (phi.symm z) (L v) = v := by
    have ht := congrArg (fun D => D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))
      (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 4) (x := x) hz)
    simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ht
    change (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) phi (phi.symm z))
      ((mfderiv 𝓘(ℝ,Model 4) (𝓡 4) phi.symm z) v) = v at ht
    exact ht
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, coefficientOneForm_extDeriv_pair _ _ hc]
  rw [physicalProjectedChartTwoForm, dif_pos hu.1,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change actualProjectedCurvatureTwoForm G E B hB (phi.symm z)
    (R.projection ⟨phi.symm z,hu.1⟩) ![L (v 0), L (v 1)] = _
  rw [physicalProjectedCurvature_eq_chartCartan G E R e B hB hSU2 hP
    j x (phi.symm z) (phi.map_target hz) hu, phi.right_inv hz, hchain, hchain]

include hSU2 hP in
/-- Genuine exterior closedness of the SAME actual physical projected tensor,
with regularity and local exactness derived from the original native connection. -/
theorem physicalProjectedChartTwoForm_closed
    (j : Fin 2) (x : Ambient d) (z : Model 4)
    (hz : letI := G.ambientCharts; z ∈ (extChartAt (𝓡 4) x).target)
    (hu : letI := G.ambientCharts;
      (extChartAt (𝓡 4) x).symm z ∈ ambientReducedFrameDomain G E R e j) :
    extDeriv (physicalProjectedChartTwoForm G E R B hB x) z = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let phi := extChartAt (𝓡 4) x
  have hpsi : ContinuousAt phi.symm z := (continuousOn_extChartAt_symm (I := 𝓡 4) x).continuousAt
    ((isOpen_extChartAt_target (I := 𝓡 4) x).mem_nhds hz)
  have hnear := hpsi.preimage_mem_nhds
    ((ambientReducedFrameDomain_open G E R e j).mem_nhds hu)
  have heq : physicalProjectedChartTwoForm G E R B hB x =ᶠ[𝓝 z]
      extDeriv (coefficientOneForm (physicalAmbientChartImaginary G E R e B j x)) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 4) x).mem_nhds hz, hnear] with y hy hyu
    exact physicalProjectedChartTwoForm_eq_extDeriv G E R e B hB hSU2 hP j x y hy hyu
  rw [heq.extDeriv_eq]
  exact extDeriv_extDeriv_apply (coefficientOneForm_contDiffAt _ _
    (physicalAmbientChartImaginary_smoothAt G E R e B j hB hP x z hz hu)) (by simp)

#print axioms coefficientOneForm_extDeriv_pair
#print axioms physicalProjectedCurvature_eq_chartCartan
#print axioms physicalProjectedChartTwoForm_eq_extDeriv
#print axioms physicalProjectedChartTwoForm_closed
end KnotHolonomy.ContractRevision20261029.ActualProjectedCurvatureClosed
end
